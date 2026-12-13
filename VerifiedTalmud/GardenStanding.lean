import VerifiedTalmud.Catalog
/-! 2b:9. Rav’s teaching transmitted through Rav Huna and Rabbi Abba. -/
namespace Talmud.GardenStanding
open Catalog

def words : List String := ["גינה", "שאני", "כדר'", "אבא", "דאמר", "ר'", "אבא", "אמר", "רב", "הונא", "אמר", "רב", "אסור", "לאדם", "לעמוד", "בשדה", "חבירו", "בשעה", "שהיא", "עומדת", "בקמותיה"]

def teaching (a b c : Person) := if (a,b,c) = («rabbi-abba»,«rav-huna»,«rav») then words.drop 12 else []
theorem wordsOfRule : teaching «rabbi-abba» «rav-huna» «rav» = ["אסור","לאדם","לעמוד","בשדה","חבירו","בשעה","שהיא","עומדת","בקמותיה"] := by decide
theorem exactOrder (a b c : Person) : (teaching a b c).length = 9 ↔ a = «rabbi-abba» ∧ b = «rav-huna» ∧ c = «rav» := by
  have e : (words.drop 12).length = 9 := by decide
  simp [teaching]
  split <;> simp_all

end Talmud.GardenStanding
