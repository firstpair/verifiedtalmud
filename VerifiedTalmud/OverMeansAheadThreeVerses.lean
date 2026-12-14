import VerifiedTalmud.Catalog
/-! 63a:8. Rav Naḥman bar Yitzḥak cites Samuel, Abaye cites Genesis, and an alternative cites Micah, one verse each. Rav Naḥman bar Yitzḥak proves it from Ahimaaz outrunning the Cushite in Samuel; Abaye proves it from Jacob passing before his family in Genesis. -/
namespace Talmud.OverMeansAheadThreeVerses
open Catalog

def words : List String := ["מאי", "משמע", "דהאי", "עובר", "לישנא", "דאקדומי", "הוא", "אמר", "ר\"נ", "בר", "יצחק", "דאמר", "קרא", "(שמואל", "ב", "יח,", "כג)", "וירץ", "אחימעץ", "דרך", "הככר", "ויעבור", "את", "הכושי", "אביי", "אמר", "מהכא", "(בראשית", "לג,", "ג)", "והוא", "עבר", "לפניהם", "ואיבעית", "אימא", "מהכא", "(מיכה", "ג", ")", "ויעבור", "מלכם", "לפניהם", "וה'", "בראשם"]

abbrev proofs (nahman abaye alternative : Nat) : Nat := nahman + abaye + alternative
def genesisReader (fromGenesis : Bool) : Person := if fromGenesis then «abaye» else «rav-nahman-b-yitzhak»

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 3 = ["בר", "יצחק", "דאמר"]) else
  if p = «abaye» then decide ((words.drop 24).take 3 = ["אביי", "אמר", "מהכא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 3 = ["אביי", "אמר", "מהכא"]) ∧
    (a = 1 → b = 1 → c = 1 → proofs a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold proofs
  omega

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 3 = ["ויעבור", "את", "הכושי"]) ∧
    (genesisReader true = «abaye» ∧ genesisReader false = «rav-nahman-b-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OverMeansAheadThreeVerses
