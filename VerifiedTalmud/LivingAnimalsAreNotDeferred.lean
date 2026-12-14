import VerifiedTalmud.Catalog
/-! 98a:10–11. The first flag marks the view that living animals are permanently deferred, the second that midday passed; the Tosefta follows Rabbi Shimon (ר"ש, Rabbi Shimon bar Yoḥai), for whom living animals are not deferred. The first flag marks separation before midday, the second the rule that midday fixes the status; an animal separated after midday was never fixed as a Paschal lamb. Ravina here is Ravina I, Rav Ashi’s colleague. -/
namespace Talmud.LivingAnimalsAreNotDeferred
open Catalog

def paragraph10 : List String := ["רב", "אשי", "אמר", "לעולם", "דמית", "לאחר", "חצות", "ור\"ש", "היא", "דאמר", "אין", "בעלי", "חיים", "נדחין"]
def paragraph11 : List String := ["רבינא", "אמר", "כגון", "שהפרישו", "אחר", "חצות", "ומתו", "בעלים", "אחר", "חצות", "וקא", "סבר", "חצות", "קבע:"]

def words : List String := paragraph10 ++ paragraph11
abbrev deferredForever (livingAnimalsDeferred middayPassed : Bool) := livingAnimalsDeferred && middayPassed
abbrev fixedByMidday (separatedBeforeMidday middayFixes : Bool) := separatedBeforeMidday && middayFixes

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["ור\"ש", "היא"]) else
  if p = «ravina-(i)» then decide ((words.drop 14).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 4 = ["אין", "בעלי", "חיים", "נדחין"]) ∧
    (deferredForever false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 8 = ["כגון", "שהפרישו", "אחר", "חצות", "ומתו", "בעלים", "אחר", "חצות"]) ∧
    (fixedByMidday false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LivingAnimalsAreNotDeferred
