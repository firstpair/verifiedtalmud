import VerifiedTalmud.Catalog
/-! 27b:7–8. A true flag means a verse supports its impurity, as Rabbi Akiva supplied. Take two thousand and one thousand cubits as stated in the two verses. -/
namespace Talmud.ThirdLoafAndCityLimits
open Catalog

def paragraph7 : List String := ["א\"ר", "יהושע", "מי", "יגלה", "עפר", "מעיניך", "רבן", "יוחנן", "בן", "זכאי", "שהיית", "אומר", "עתיד", "דור", "אחר", "לטהר", "ככר", "שלישי", "שאין", "לו", "מקרא", "מן", "התורה", "שהוא", "טמא", "והלא", "ר'", "עקיבא", "תלמידך", "מביא", "לו", "מקרא", "מן", "התורה", "שהוא", "טמא", "שנאמר", "כל", "אשר", "בתוכו", "יטמא"]
def paragraph8 : List String := ["בו", "ביום", "דרש", "ר'", "עקיבא", "(במדבר", "לה,", "ה)", "ומדותם", "מחוץ", "לעיר", "את", "פאת", "קדמה", "אלפים", "באמה", "וגו'", "ומקרא", "אחר", "אמר", "(במדבר", "לה,", "ד)", "מקיר", "העיר", "וחוצה", "אלף", "אמה", "סביב"]

def words : List String := paragraph7 ++ paragraph8
abbrev impure (hasVerse : Bool) := hasVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 7).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 27).take 1 = ["עקיבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 6 = ["עתיד", "דור", "אחר", "לטהר", "ככר", "שלישי"]) ∧
    (impure v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 55).take 2 = ["אלפים", "באמה"] ∧
     (words.drop 67).take 3 = ["אלף", "אמה", "סביב"]) ∧
    (a = 2000 → b = 1000 → a = 2*b ∧ a - b = 1000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdLoafAndCityLimits
