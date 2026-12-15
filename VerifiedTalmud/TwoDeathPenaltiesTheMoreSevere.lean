import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81a:5. The father of Rav Yosef bar Ḥama asks Rabba bar Natan; the numbers rank the two penalties by severity, and the sentence is the more severe. Ezekiel 18 lists bloodshed, adultery and idolatry and ends with stoning; ranking stoning 4, the sword 2 and strangling 1, the sentence is stoning. -/
namespace Talmud.TwoDeathPenaltiesTheMoreSevere
open Catalog

def words : List String := ["בעא", "מניה", "(אבוה)", "דרב", "יוסף", "בר", "חמא", "מרבה", "בר", "נתן", "מנא", "הא", "מילתא", "דאמור", "רבנן", "מי", "שנתחייב", "שתי", "מיתות", "ב\"ד", "נידון", "בחמורה", "דכתיב", "(יחזקאל", "יח,", "י)", "והוליד", "בן", "פריץ", "שופך", "דם", "[וגו']", "אל", "ההרים", "אכל", "ואת", "אשת", "רעהו", "טמא", "ואל", "הגלולים", "נשא", "עיניו"]

abbrev sentence (a b : Nat) : Nat := if a ≥ b then a else b

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-natan» then decide ((words.drop 7).take 3 = ["מרבה", "בר", "נתן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 20).take 3 = ["נידון", "בחמורה", "דכתיב"]) ∧
    (sentence a b ≥ a ∧ sentence a b ≥ b) := by
  refine ⟨by decide, ?_⟩
  unfold sentence
  split <;> omega

theorem consequence  :
    (inPassage «rabba-b-natan» = true ∧
     (words.drop 39).take 4 = ["ואל", "הגלולים", "נשא", "עיניו"]) ∧
    (sentence 2 4 = 4 ∧ sentence 4 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDeathPenaltiesTheMoreSevere
