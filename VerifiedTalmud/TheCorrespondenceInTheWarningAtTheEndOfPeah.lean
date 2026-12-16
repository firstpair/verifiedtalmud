import VerifiedTalmud.Catalog
/-! 8:8:3. Read the closing word as referring to the same condition that was feigned. Model the rhetoric of the passage alone, without drawing any conclusion about real disability. Use identity of the sign as the correspondence test. This is a consequence of that reading, without assuming the prediction is true. -/
namespace Talmud.TheCorrespondenceInTheWarningAtTheEndOfPeah
open Catalog

def words : List String := ["הַמְּסַמֵּא", "אֶת", "עֵינוֹ", "וְהַמְּנַפֵּחַ", "אֶת", "שׁוֹקָיו", "וְהַמְּצַבֵּא", "אֶת", "כְּרֵיסוֹ", "אֵינוֹ", "נִפְטָר", "מִן", "הָעוֹלָם", "עַד", "שֶׁיְּהִי", "לוֹ", "כֵּן."]

inductive Sign1149 where
  | eye | legs | belly
  deriving DecidableEq
open Sign1149
abbrev matches1149 (claimed actual : Sign1149) := claimed = actual

theorem textualCase (s : Sign1149) :
    ((words.drop 0).take 17 = ["הַמְּסַמֵּא", "אֶת", "עֵינוֹ", "וְהַמְּנַפֵּחַ", "אֶת", "שׁוֹקָיו", "וְהַמְּצַבֵּא", "אֶת", "כְּרֵיסוֹ", "אֵינוֹ", "נִפְטָר", "מִן", "הָעוֹלָם", "עַד", "שֶׁיְּהִי", "לוֹ", "כֵּן."]) ∧
    (matches1149 s eye ∨ matches1149 s legs ∨ matches1149 s belly) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [matches1149]

theorem consequence (a b c : Sign1149) :
    ((words.drop 9).take 8 = ["אֵינוֹ", "נִפְטָר", "מִן", "הָעוֹלָם", "עַד", "שֶׁיְּהִי", "לוֹ", "כֵּן."]) ∧
    (matches1149 a c → matches1149 b c → a = b) := by
  refine ⟨by decide, ?_⟩
  intro ha hb
  exact Eq.trans ha (Eq.symm hb)

end Talmud.TheCorrespondenceInTheWarningAtTheEndOfPeah
