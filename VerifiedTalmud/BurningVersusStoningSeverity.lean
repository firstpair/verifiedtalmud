import VerifiedTalmud.Catalog
/-! 10:6:3. Methods are coded 0 stoning, 1 burning, 2 decapitation, 3 strangulation, ranked by severity. The flag marks that we follow Rebbi Simeon. He says burning is worse than stoning; the rabbis say stoning is worse. Rebbi Simeon in this Tannaitic dispute is taken as Rabbi Shimon bar Yoḥai. With the same coding, Rebbi Simeon says strangulation is worse than decapitation; the rabbis say decapitation is worse. -/
namespace Talmud.BurningVersusStoningSeverity
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "חֲמוּרָה", "שְׂרֵיפָה", "מִסְּקִילָה.", "וְרַבָּנִין", "אָמְרִין.", "חֲמוּרָה", "סְקִילָה", "מִשְּׂרֵיפָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "חָמוּר", "חֶנֶק", "מֵהֶרֶג.", "וְרַבָּנִין", "אָמְרִין.", "חָמוּר", "הֶרֶג", "מֵחֶנֶק."]

def rank : Bool → Nat → Nat
  | false, 0 => 4
  | false, 1 => 3
  | false, 2 => 2
  | false, _ => 1
  | true, 1 => 4
  | true, 0 => 3
  | true, 3 => 2
  | true, _ => 1
abbrev worse (simeonView : Bool) (a b : Nat) : Bool := decide (rank simeonView b < rank simeonView a)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["חֲמוּרָה", "שְׂרֵיפָה", "מִסְּקִילָה."]) ∧
    (worse s 1 0 = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 3 = ["חָמוּר", "חֶנֶק", "מֵהֶרֶג."]) ∧
    (worse s 3 2 = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BurningVersusStoningSeverity
