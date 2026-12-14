import VerifiedTalmud.Catalog
/-! 95b:2–3. The verse requires song on a night sanctified as a festival; the second flag marks that sanctification. The verse excludes only a non-festival night, not the day; at the daytime slaughter Hallel is required either way. -/
namespace Talmud.HallelAtTheEatingAndAtTheSlaughter
open Catalog

def paragraph2 : List String := ["הראשון", "טעון", "הלל", "באכילתו", "וכו':", "מנא", "הני", "מילי", "א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יהוצדק", "אמר", "קרא", "(ישעיהו", "ל,", "כט)", "השיר", "יהיה", "לכם", "כליל", "התקדש", "חג", "לילה", "המקודש", "לחג", "טעון", "הלל", "לילה", "שאין", "מקודש", "לחג", "אין", "טעון", "הלל:"]
def paragraph3 : List String := ["זה", "וזה", "טעונין", "הלל", "בעשייתן", "כו':", "מ\"ט", "איבעית", "אימא", "לילה", "קא", "ממעט", "יום", "לא", "קא", "ממעט", "ואיבעית", "אימא", "אפשר", "ישראל", "שוחטין", "את", "פסחיהן", "ונוטלין", "את", "לולביהן", "ואין", "אומרים", "הלל:"]

def words : List String := paragraph2 ++ paragraph3
abbrev hallelRequired (isNight sanctifiedNight : Bool) := !isNight || sanctifiedNight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["יוחנן", "משום"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "יהוצדק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 31).take 6 = ["לילה", "שאין", "מקודש", "לחג", "אין", "טעון"]) ∧
    (hallelRequired true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 50).take 4 = ["יום", "לא", "קא", "ממעט"]) ∧
    (hallelRequired false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HallelAtTheEatingAndAtTheSlaughter
