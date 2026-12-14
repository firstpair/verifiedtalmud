import VerifiedTalmud.Catalog
/-! 11b:8–10. Ulla reports Rabbi Elazar: he is exempt, for he handed it to a responsible person. The first flag selects Rava’s view; the second marks an owner who trusts the second bailee. The owner can say: I trust your oath, not his. When the owner does not trust the second bailee, liability follows Rava’s view. -/
namespace Talmud.BaileeWhoHandedOverToABailee
open Catalog

def paragraph8 : List String := ["ואמר", "עולא", "א\"ר", "אלעזר", "שומר", "שמסר", "לשומר", "פטור", "ולא", "מיבעיא", "שומר", "חנם", "שמסר", "לשומר", "שכר", "דעלויי", "עלייה", "לשמירתו", "אלא", "אפילו", "שומר", "שכר", "שמסר", "לשומר", "חנם", "דהשתא", "גרועי", "גרעיה", "לשמירתו", "נמי", "פטור", "שהרי", "מסר", "לבן", "דעת"]
def paragraph9 : List String := ["רבא", "אמר", "שומר", "שמסר", "לשומר", "חייב", "ולא", "מיבעיא", "שומר", "שכר", "שמסר", "לשומר", "חנם", "דגרועי", "גרעיה", "לשמירתו", "אלא", "אפילו", "שומר", "חנם", "שמסר", "לשומר", "שכר", "חייב"]
def paragraph10 : List String := ["דאמר", "ליה", "את", "מהימנת", "לי", "בשבועה", "האי", "לא", "מהימן", "לי", "בשבועה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev firstLiable (ravaView ownerTrustsSecond : Bool) := ravaView && !ownerTrustsSecond

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["שהרי", "מסר", "לבן", "דעת"]) ∧
    (firstLiable false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 61).take 9 = ["את", "מהימנת", "לי", "בשבועה", "האי", "לא", "מהימן", "לי", "בשבועה"]) ∧
    (firstLiable r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BaileeWhoHandedOverToABailee
