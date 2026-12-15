import VerifiedTalmud.Catalog
/-! 118b:19. For you, your colleagues and the colleagues of your colleagues: three groups. The speaker and addressee are bracketed alternatives (Rabbi Yishmael, Rabbi, Rabbi Yishmael son of Rabbi Yosei) and are left unnamed. Her gain shall not be stored for herself, for it shall be for those who sit before the Lord; the flags mark that the wealth goes to the Sages and that they sit before the Lord. -/
namespace Talmud.StoredForYouAndYourColleagues
open Catalog

def words : List String := ["אמר", "רבי", "(ישמעאל)", "לרבי", "ואמרי", "לה", "(לר'", "ישמעאל", "בר", "יוסי)", "הני", "למן", "לך", "ולחברך", "ולחברותך", "שנאמר", "(ישעיהו", "כג,", "יח)", "סחרה", "ואתננה", "קודש", "לה'", "לא", "יאצר", "ולא", "יחסן", "כי", "ליושבים", "לפני", "ה'", "יהיה", "וגו'"]

abbrev beneficiaries : List String := ["you", "your colleagues", "your colleagues’ colleagues"]
abbrev hoarded (forSages sitsBeforeLord : Bool) : Bool := !(forSages && sitsBeforeLord)

theorem textualCase  :
    ((words.drop 10).take 5 = ["הני", "למן", "לך", "ולחברך", "ולחברותך"]) ∧
    (beneficiaries.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 23).take 4 = ["לא", "יאצר", "ולא", "יחסן"]) ∧
    (hoarded true true = false ∧ hoarded false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StoredForYouAndYourColleagues
