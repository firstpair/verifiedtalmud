import VerifiedTalmud.Catalog
/-! 105b:17. The first role is the sender Anan, the second the recipient Rav Naḥman. Rav Naḥman infers kinship. Allowing an independent ground such as the interaction just narrated gives the same disqualification without kinship. -/
namespace Talmud.AnansReferralAndTheKinshipInference
open Catalog

def words : List String := ["אמר", "ליה", "קבולי", "לא", "בעינן", "דאיקביל", "השתא", "דאמרת", "לי", "טעמא", "מקבילנא", "שדריה", "לקמיה", "דרב", "נחמן", "שלח", "ליה", "נידייניה", "מר", "להאי", "גברא", "דאנא", "ענן", "פסילנא", "ליה", "לדינא", "אמר", "מדשלח", "לי", "הכי", "שמע", "מינה", "קריביה", "הוא", "הוה", "קאים", "דינא", "דיתמי", "קמיה", "אמר"]

abbrev referral := («rav-anan»,«rav-nachman-b-yaakov»)
abbrev disqualified (kin other : Bool) := kin || other

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 22).take 1 = ["ענן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 4 = ["שדריה", "לקמיה", "דרב", "נחמן"] ∧
     (words.drop 21).take 5 = ["דאנא", "ענן", "פסילנא", "ליה", "לדינא"]) ∧
    (referral.1 = «rav-anan» ∧ referral.2 = «rav-nachman-b-yaakov» ∧ referral.1 ≠ referral.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 7 = ["מדשלח", "לי", "הכי", "שמע", "מינה", "קריביה", "הוא"]) ∧
    (disqualified false true = true ∧ disqualified true false = disqualified false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnansReferralAndTheKinshipInference
