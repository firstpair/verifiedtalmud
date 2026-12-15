import VerifiedTalmud.Catalog
/-! 25a:13. Rav Ḥisda reports it in the name of Rav Yirmeya bar Abba; the rule continues in the next paragraph. The flags mark slaughtering and placing as required; the duty is met by one who slaughters only if he places, and binds no one who did not slaughter. -/
namespace Talmud.SlaughtererMustPlace
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "רב", "ירמיה", "בר", "אבא", "השוחט", "צריך", "שיתן"]

abbrev duty (slaughters places : Bool) : Bool := !slaughters || places
abbrev speaker : Person := «rav-chisda»
abbrev source : Person := «rav-yirmeyah-b-abba»

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 4).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "חסדא", "אמר", "רב", "ירמיה", "בר", "אבא"]) ∧
    (speaker = «rav-chisda» ∧ source = «rav-yirmeyah-b-abba») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 8).take 3 = ["השוחט", "צריך", "שיתן"]) ∧
    (duty true p = p ∧ duty false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SlaughtererMustPlace
