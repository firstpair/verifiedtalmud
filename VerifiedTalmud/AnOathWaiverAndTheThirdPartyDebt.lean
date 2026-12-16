import VerifiedTalmud.Catalog
/-! 9:2:3. In the opening deposit or debt dispute the heirs owe no oath. Apply the hypothetical exemption to the competing claimants. Track whether either test distinguishes the claims. The terse reply contrasts scriptural status without expressly assigning its two pronouns, so leave the orientation open. -/
namespace Talmud.AnOathWaiverAndTheThirdPartyDebt
open Catalog

def words : List String := ["הַגַּע", "עַצְמָךְ", "שֶׁפְּטוּרִין", "מִן", "הַשְּׁבוּעָה.", "זוֹ", "תוֹרָה", "וְזוֹ", "אֵינָהּ", "תּוֹרָה."]

abbrev oathEdge1076 (exempt : Bool) := (!exempt) && !false
abbrev distinguish1076 (exempt heirTorah otherTorah : Bool) := oathEdge1076 exempt || (heirTorah != otherTorah)

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["הַגַּע", "עַצְמָךְ", "שֶׁפְּטוּרִין", "מִן", "הַשְּׁבוּעָה."]) ∧
    (oathEdge1076 e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 0).take 10 = ["הַגַּע", "עַצְמָךְ", "שֶׁפְּטוּרִין", "מִן", "הַשְּׁבוּעָה.", "זוֹ", "תוֹרָה", "וְזוֹ", "אֵינָהּ", "תּוֹרָה."]) ∧
    (distinguish1076 true a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AnOathWaiverAndTheThirdPartyDebt
