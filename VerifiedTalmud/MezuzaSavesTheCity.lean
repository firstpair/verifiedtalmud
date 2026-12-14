import VerifiedTalmud.Catalog
/-! 113a:3. The flags mark an idolatrous city and a mezuza in it. On Rabbi Eliezer’s view (the abbreviation is left unnamed) a single mezuza prevents it. All its spoil must be burned, and a mezuza with the divine name may not be destroyed; without one, the city is condemned. -/
namespace Talmud.MezuzaSavesTheCity
open Catalog

def words : List String := ["כתבי", "הקדש", "יגנזו:", "מתניתין", "דלא", "כר\"א", "דתניא", "ר\"א", "אומר", "כל", "עיר", "שיש", "בה", "אפי'", "מזוזה", "אחת", "אינה", "נעשית", "עיר", "הנדחת", "שנא'", "(דברים", "יג,", "יז)", "ושרפת", "באש", "את", "העיר", "ואת", "כל", "שללה", "כליל", "והיכא", "דאיכא", "מזוזה", "לא", "אפשר", "דכתיב", "(דברים", "יב,", "ד)", "לא", "תעשון", "כן", "לה'", "אלהיכם:"]

abbrev condemned (idolatrous hasMezuza : Bool) : Bool := idolatrous && !hasMezuza

theorem textualCase (i : Bool) :
    ((words.drop 15).take 5 = ["אחת", "אינה", "נעשית", "עיר", "הנדחת"]) ∧
    (condemned i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 32).take 5 = ["והיכא", "דאיכא", "מזוזה", "לא", "אפשר"]) ∧
    (condemned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MezuzaSavesTheCity
