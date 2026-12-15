import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71a:20. The flags mark a known place and a report explaining it. There was a place called “the quarantined ruin”, attesting a house destroyed for leprosy. Rabbi Eliezer son of Rabbi Tzadok, who reports it, is left unnamed: the catalog cannot yet tell his entries apart. He saw a marked place and was told that leprous stones had been cleared there; without such a report a mark proves nothing. -/
namespace Talmud.LeprousStonesNearAkko
open Catalog

def words : List String := ["תניא", "אמר", "רבי", "אליעזר", "בר'", "צדוק", "מקום", "היה", "בתחום", "עזה", "והיו", "קורין", "אותו", "חורבתא", "סגירתא", "אמר", "רבי", "שמעון", "איש", "כפר", "עכו", "פעם", "אחת", "הלכתי", "לגליל", "וראיתי", "מקום", "שמציינין", "אותו", "ואמרו", "אבנים", "מנוגעות", "פינו", "לשם:"]

abbrev attested (placeKnown reportGiven : Bool) : Bool := placeKnown && reportGiven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-of-kefar-akko» then decide ((words.drop 16).take 5 = ["רבי", "שמעון", "איש", "כפר", "עכו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-of-kefar-akko» = true ∧
     (words.drop 10).take 5 = ["והיו", "קורין", "אותו", "חורבתא", "סגירתא"]) ∧
    (attested true true = true ∧ attested p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-of-kefar-akko» = true ∧
     (words.drop 25).take 8 = ["וראיתי", "מקום", "שמציינין", "אותו", "ואמרו", "אבנים", "מנוגעות", "פינו"]) ∧
    (attested true true = true ∧ attested false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeprousStonesNearAkko
