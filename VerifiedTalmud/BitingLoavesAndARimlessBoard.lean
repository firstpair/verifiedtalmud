import VerifiedTalmud.Catalog
/-! 48b:4–5. The flags mark Babylonian loaves that stick to one another and Rabbi Ḥanina’s view. Rabbi Yehoshua ben Levi limits it to such loaves; Rabbi Ḥanina says even cakes. The flags mark a rim and the need for the inside of a vessel. Rabbi Yirmeya asks whether the inside or the airspace of a vessel is required; the question stands unresolved. -/
namespace Talmud.BitingLoavesAndARimlessBoard
open Catalog

def paragraph4 : List String := ["א\"ל", "והא", "איתמר", "עלה", "אמר", "רבי", "יהושע", "בן", "לוי", "לא", "שנו", "אלא", "ככרות", "של", "בבל", "שנושכות", "זו", "מזו", "אבל", "כעכין", "לא", "הא", "איתמר", "עלה", "א\"ר", "חנינא", "אפי'", "כעכין"]
def paragraph5 : List String := ["בעי", "ר'", "ירמיה", "טבלא", "שאין", "לה", "לבזבזין", "מהו", "תוך", "כלי", "בעינן", "והא", "ליכא", "או", "דילמא", "אויר", "כלי", "בעינן", "והא", "איכא", "תיקו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev combines (biting haninaView : Bool) := biting || haninaView
abbrev vesselJoins (hasRim insideNeeded : Bool) := hasRim || !insideNeeded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 25).take 1 = ["חנינא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 2 = ["ירמיה", "טבלא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 9).take 9 = ["לא", "שנו", "אלא", "ככרות", "של", "בבל", "שנושכות", "זו", "מזו"]) ∧
    (combines true h = true ∧ combines false false = false ∧ combines false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 31).take 5 = ["טבלא", "שאין", "לה", "לבזבזין", "מהו"]) ∧
    (vesselJoins true i = true ∧ vesselJoins false true = false ∧ vesselJoins false false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BitingLoavesAndARimlessBoard
