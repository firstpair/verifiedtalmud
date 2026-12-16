import VerifiedTalmud.Catalog
/-! 8:1:3. Distinguish eligibility under the argument from rank under the concluding rule. Smaller ranks represent closer kin. Assume ranks are given. The verse supplies the preference for closer kin, without assigning every rank here. -/
namespace Talmud.ReciprocalInheritanceAndPriority
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "בֵּן", "אֶת", "הָאָב.", "הָאָב", "אֶת", "הַבֵּן.", "מָה", "אִם", "הַבֵּן", "שֶׁאֵינוֹ", "בָא", "אֶלָּא", "מִכוֹחַ", "הָאָב", "הֲרֵי", "הוּא", "יוֹרְשׁוֹ.", "הָאָב", "שֶׁאֵין", "הַבֵּן", "בָּא", "אֶלָּא", "מִכּוֹחוֹ", "אֵינוֹ", "דִין", "שֶׁיּוֹרְשׁוֹ.", "אָמַר", "קְרָא", "קָרוֹב.", "קָרוֹב", "קוֹדֵם."]

abbrev precedes358 (a b : Nat) := a < b

theorem textualCase (c f : Nat) :
    ((words.drop 19).take 9 = ["הָאָב", "שֶׁאֵין", "הַבֵּן", "בָּא", "אֶלָּא", "מִכּוֹחוֹ", "אֵינוֹ", "דִין", "שֶׁיּוֹרְשׁוֹ."]) ∧
    (precedes358 c f → ¬ precedes358 f c) := by
  refine ⟨by decide, ?_⟩
  unfold precedes358
  omega

theorem consequence (a b c : Nat) :
    ((words.drop 28).take 5 = ["אָמַר", "קְרָא", "קָרוֹב.", "קָרוֹב", "קוֹדֵם."]) ∧
    (precedes358 a b → precedes358 b c → precedes358 a c) := by
  refine ⟨by decide, ?_⟩
  unfold precedes358
  omega

end Talmud.ReciprocalInheritanceAndPriority
