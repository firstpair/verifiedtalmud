import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:21. Rabba bar Rav Sheila transmits this through Rav Mattana. Isolate the root case from the earlier discussion of numerical majorities reported by Ulla from Ben Zakkai. For any positive vertebral threshold a root criterion can apply even at zero lost vertebrae. The next page quotes Rav Yehuda in Shmuel’s name applying the two schools’ thresholds. Use the reply distinguishing the vertebra without a rib. With the independent root condition absent, the thresholds divide on exactly one loss. -/
namespace Talmud.TheRibAndTheVertebra
open Catalog

def words : List String := ["נעקרה", "צלע", "מעיקרה", "טרפה", "ורמינהו"]
def context52ap20 : List String := ["אמר", "רבה", "בר", "רב", "שילא", "אמר", "רב", "מתנא", "אמר", "שמואל", "נעקרה", "צלע", "מעיקרה", "וגולגולת", "שנחבסה", "ברובה", "ובשר", "החופה", "את", "רוב", "הכרס", "ברובו", "טרפה"]
def context52bp1 : List String := ["כמה", "חסרון", "בשדרה", "בית", "שמאי", "אומרים", "שתי", "חוליות", "ובית", "הלל", "אומרים", "חוליא", "אחת", "ואמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "לטרפה"]
def context52ap7 : List String := ["אמר", "עולא", "בן", "זכאי", "אמר", "נעקרו", "ברוב", "צד", "אחד", "נשתברו", "ברוב", "שני", "צדדין", "רבי", "יוחנן", "אמר", "בין", "נעקרו", "בין", "נשתברו", "ברוב", "שני", "צדדין"]
def context52bp2 : List String := ["הכא", "צלע", "בלא", "חוליא", "התם", "חוליא", "בלא", "צלע"]
def context52bp3 : List String := ["בשלמא", "צלע", "בלא", "חוליא", "משכחת", "לה", "אלא", "חוליא", "בלא", "צלע", "היכי", "משכחת", "לה", "בשילהי", "כפלי"]


def defect (root : Bool) (bones threshold : Nat) : Prop := root = true ∨ threshold ≤ bones

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((context52ap20.drop 1).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  if p = «rav-matenah» then decide ((context52ap20.drop 6).take 2 = ["רב", "מתנא"]) else
  if p = «shmuel-(amora)» then decide ((context52ap20.drop 9).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context52bp1.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «ben-zakkai-ribs» then decide ((context52ap7.drop 2).take 2 = ["בן", "זכאי"]) else
  if p = «ulla» then decide ((context52ap7.drop 1).take 1 = ["עולא"]) else
  false

theorem root (n limit : Nat) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «ben-zakkai-ribs» = true ∧
     (words.drop 0).take 4 = ["נעקרה", "צלע", "מעיקרה", "טרפה"]) ∧
    (0 < limit → (defect true 0 limit ∧ ¬defect false 0 limit) ∧ ((defect true n limit ∧ ¬defect false n limit) ↔ n < limit)) := by
  refine ⟨by decide, ?_⟩
  simp [defect]
  omega

theorem withoutRib (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context52bp2.drop 1).take 7 = ["צלע", "בלא", "חוליא", "התם", "חוליא", "בלא", "צלע"] ∧
     (context52bp3.drop 13).take 2 = ["בשילהי", "כפלי"] ∧
     (words.drop 4).take 1 = ["ורמינהו"]) ∧
    ((defect false n 1 ∧ ¬defect false n 2) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [defect]
  omega

end Talmud.TheRibAndTheVertebra
