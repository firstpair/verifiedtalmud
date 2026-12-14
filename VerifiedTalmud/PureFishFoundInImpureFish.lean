import VerifiedTalmud.Catalog
/-! 7b:18–19. Rav Sheshet: found by the excretory passage; Rav Pappa: by the gullet; Rav Naḥman: found whole. One each. The flags mark a pure fish found inside and the majority rule that fish spawn their own kind. Together they count as if it were swallowed before us. -/
namespace Talmud.PureFishFoundInImpureFish
open Catalog

def paragraph18 : List String := ["אמר", "רב", "ששת", "כגון", "שמצאו", "דרך", "הריעי", "רב", "פפא", "אמר", "כגון", "שמצאו", "דרך", "בית", "הבליעה", "רב", "נחמן", "אמר", "כגון", "שמצאו", "שלם"]
def paragraph19 : List String := ["רב", "אשי", "אמר", "רוב", "דגים", "במינן", "משריצין", "וכמי", "שבלע", "לפנינו", "דמי:"]

def words : List String := paragraph18 ++ paragraph19
abbrev answers (sheshet pappa nahman : Nat) : Nat := sheshet + pappa + nahman
abbrev deemedSwallowed (foundInside mostSpawnByKind : Bool) := foundInside && mostSpawnByKind

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (s p n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["כגון", "שמצאו", "דרך", "הריעי"] ∧
     (words.drop 10).take 5 = ["כגון", "שמצאו", "דרך", "בית", "הבליעה"] ∧
     (words.drop 18).take 3 = ["כגון", "שמצאו", "שלם"]) ∧
    (s = 1 → p = 1 → n = 1 → answers s p n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold answers
  omega

theorem consequence (f m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 8 = ["רוב", "דגים", "במינן", "משריצין", "וכמי", "שבלע", "לפנינו", "דמי:"]) ∧
    (deemedSwallowed f m = true ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.PureFishFoundInImpureFish
