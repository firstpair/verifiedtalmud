import VerifiedTalmud.Catalog
/-! 39b:9–11. View 0 is Rabbi Yehuda, 1 Rabbi Eliezer ben Ya’akov (abbreviated in the text and not linked), 2 Rabbi Yosei. The flag says the testicles are crushed or bruised rather than torn or cut. Rabbi Yehuda counts both as blemishes, Rabbi Eliezer ben Ya’akov neither. Rabbi Yosei counts crushed testicles as a blemish because they are no longer intact, but not torn or cut ones, which are still present. The objection in the first paragraph, that his view fits neither reading of internal lack, is what forces this explanation. -/
namespace Talmud.CrushedOrTornTesticlesViews
open Catalog

def paragraph9 : List String := ["ותסברא", "רבי", "יוסי", "מאי", "קסבר", "אי", "קסבר", "חסרון", "מבפנים", "שמיה", "חסרון", "אפי'", "נתוק", "וכרות", "נמי", "ואי", "קסבר", "לא", "שמיה", "חסרון", "אפי'", "מעוך", "וכתות", "נמי", "לא"]
def paragraph10 : List String := ["אלא", "הכא", "במומים", "שבגלוי", "קמיפלגי", "רבי", "יהודה", "סבר", "מעוך", "וכתות", "הוי", "מומא", "דמיכווצן", "נתוק", "וכרות", "הוי", "מומא", "דהא", "תליין", "ר\"א", "בן", "יעקב", "סבר", "מעוך", "וכתות", "לא", "הוי", "מומא", "דמעיקרא", "נמי", "זמנין", "דמיכווצן", "נתוק", "וכרות", "לא", "הוי", "מומא", "דמעיקרא", "נמי", "זימנין", "דתליין"]
def paragraph11 : List String := ["ור'", "יוסי", "סבר", "מעוך", "וכתות", "הוי", "מומא", "דהא", "ליתנהו", "נתוק", "וכרות", "לא", "הוי", "מומא", "דהא", "איתנהו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev blemish (view : Nat) (crushed : Bool) : Bool := if view = 0 then true else if view = 1 then false else crushed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 5 = ["ותסברא", "רבי", "יוסי", "מאי", "קסבר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 4 = ["רבי", "יהודה", "סבר", "מעוך"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 7 = ["רבי", "יהודה", "סבר", "מעוך", "וכתות", "הוי", "מומא"]) ∧
    (blemish 0 true = true ∧ blemish 0 false = true ∧ blemish 1 true = false ∧ blemish 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 75).take 7 = ["נתוק", "וכרות", "לא", "הוי", "מומא", "דהא", "איתנהו:"]) ∧
    (blemish 2 c = c ∧ blemish 2 false ≠ blemish 0 false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CrushedOrTornTesticlesViews
