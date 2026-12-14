import VerifiedTalmud.Catalog
/-! 7a:16–19. The first flag selects Rabbi Eliezer, the second that a special verse applies. From the offspring of a tereifa we learn that in general Rabbi Eliezer forbids and Rabbi Yehoshua permits. For Rabbi Eliezer the verse’s extra “lamb” permits a lamb from any parents; for Rabbi Yehoshua the extra words require a ram as father and a ewe as mother. Each reverses his general rule here. -/
namespace Talmud.LambFromAnyFlock
open Catalog

def paragraph16 : List String := ["למימרא", "דרבי", "אליעזר", "סבר", "זה", "וזה", "גורם", "מותר", "ור'", "יהושע", "סבר", "זה", "וזה", "גורם", "אסור"]
def paragraph17 : List String := ["והא", "איפכא", "שמעינן", "להו", "ולד", "טריפה", "רבי", "אליעזר", "אומר", "לא", "יקרב", "לגבי", "מזבח", "ורבי", "יהושע", "אומר", "יקרב", "לגבי", "מזבח"]
def paragraph18 : List String := ["בעלמא", "סבר", "ר'", "אליעזר", "זה", "וזה", "גורם", "אסור", "ושאני", "הכא", "דאם", "כן", "נכתוב", "קרא", "שה", "כשבים", "ועזים", "שה", "ושה", "למה", "לי", "שמע", "מינה", "שה", "מכל", "מקום"]
def paragraph19 : List String := ["ורבי", "יהושע", "אמר", "לך", "בעלמא", "זה", "וזה", "גורם", "מותר", "והכא", "אם", "כן", "לכתוב", "קרא", "שור", "כשב", "ועז", "כשבים", "ועזים", "למה", "לי", "ש\"מ", "עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev permits (eliezer verseHere : Bool) : Bool := if verseHere then eliezer else !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["דרבי", "אליעזר", "סבר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 3 = ["יהושע", "סבר", "זה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 7 = ["ולד", "טריפה", "רבי", "אליעזר", "אומר", "לא", "יקרב"]) ∧
    (permits true false = false ∧ permits false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 55).take 5 = ["שמע", "מינה", "שה", "מכל", "מקום"]) ∧
    (permits e true = e ∧ permits e true ≠ permits e false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LambFromAnyFlock
