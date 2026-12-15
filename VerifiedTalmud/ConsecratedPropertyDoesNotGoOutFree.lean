import VerifiedTalmud.Catalog
/-! 33a:16–18. The flags mark that the house was sold and that it was consecrated. Its sale goes out free, but consecrated property goes out only by redemption. The flags mark that the property is an ancestral field and that it was not redeemed. Rabbi Oshaya reads the verse as singling out the field; other consecrated property stays as it is. -/
namespace Talmud.ConsecratedPropertyDoesNotGoOutFree
open Catalog

def paragraph16 : List String := ["מה", "תלמוד", "לאמר", "ממכר", "ממכריו", "יוצא", "בחנם", "ואין", "הקדש", "יוצא", "בחנם", "אלא", "בפדיון"]
def paragraph17 : List String := ["ופליגא", "דר'", "אושעיא", "דאמר", "ר'", "אושעיא", "הכל", "היו", "בכלל", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו"]
def paragraph18 : List String := ["כשפרט", "הכתוב", "בשדה", "אחוזה", "(ויקרא", "כז,", "כא)", "והיה", "השדה", "בצאתו", "ביובל", "קדש", "לה'", "שדה", "הוא", "דפרק", "ליה", "ונפקא", "לכהנים", "אבל", "הנך", "כדקיימי", "קיימי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev freeAtJubilee (sold consecrated : Bool) : Bool := sold && !consecrated
abbrev toPriests (isField unredeemed : Bool) : Bool := isField && unredeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 17).take 2 = ["ר'", "אושעיא"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 4).take 7 = ["ממכריו", "יוצא", "בחנם", "ואין", "הקדש", "יוצא", "בחנם"]) ∧
    (freeAtJubilee s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (f u : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 42).take 6 = ["שדה", "הוא", "דפרק", "ליה", "ונפקא", "לכהנים"]) ∧
    (toPriests f u = true ↔ f = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases u <;> decide

end Talmud.ConsecratedPropertyDoesNotGoOutFree
