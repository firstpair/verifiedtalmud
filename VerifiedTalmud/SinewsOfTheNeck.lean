import VerifiedTalmud.Catalog
/-! 83b:4. The flag says whether they are neck sinews. Neck sinews. -/
namespace Talmud.SinewsOfTheNeck
open Catalog

def words : List String := ["תנן", "העצמות", "והגידים", "והנותר", "ישרפו", "בט\"ז", "הני", "גידין", "היכי", "דמי", "אילימא", "גידי", "בשר", "ניכלינהו", "ואי", "דאיתותר", "היינו", "נותר", "אלא", "פשיטא", "גידי", "צואר"]

abbrev burned2928 (neck : Bool) : Bool := neck

theorem textualCase  :
    ((words.drop 6).take 4 = ["הני", "גידין", "היכי", "דמי"]) ∧
    (burned2928 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["אלא", "פשיטא", "גידי", "צואר"]) ∧
    (burned2928 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinewsOfTheNeck
