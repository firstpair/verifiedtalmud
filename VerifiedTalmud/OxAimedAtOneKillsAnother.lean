import VerifiedTalmud.Catalog
/-! 44b:9–10. The flags mark killing the one aimed at and Rabbi Shimon’s view. He exempts the ox unless it killed the one it aimed at; the mishna, which does not follow him, holds it liable. Plain Rabbi Shimon in a baraita is taken to be Rabbi Shimon bar Yoḥai. The flags mark intent toward the victim and killing that victim. “The ox shall be stoned and its owner also shall die”: as the owner dies only for killing the one he intended, so does the ox. -/
namespace Talmud.OxAimedAtOneKillsAnother
open Catalog

def paragraph9 : List String := ["נתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם", "[וכו']", "פטור", "הא", "נתכוין", "להרוג", "את", "זה", "והרג", "את", "זה", "חייב", "מתניתין", "דלא", "כר'", "שמעון", "דתניא", "ר'", "שמעון", "אומר", "אפילו", "נתכוין", "להרוג", "את", "זה", "והרג", "את", "זה", "פטור"]
def paragraph10 : List String := ["מ\"ט", "דרבי", "שמעון", "דאמר", "קרא", "(שמות", "כא,", "כט)", "השור", "יסקל", "וגם", "בעליו", "יומת", "כמיתת", "בעלים", "כך", "מיתת", "השור", "מה", "בעלים", "עד", "דמיכוין", "ליה", "אף", "שור", "נמי", "עד", "דמיכוין", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev oxStoned (killedIntended shimonView : Bool) := killedIntended || !shimonView
abbrev ownerLiable (intended killedThatOne : Bool) := intended && killedThatOne

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (k v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 9 = ["אפילו", "נתכוין", "להרוג", "את", "זה", "והרג", "את", "זה", "פטור"]) ∧
    (oxStoned false true = false ∧ oxStoned true v = true ∧ oxStoned k false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 5 = ["כמיתת", "בעלים", "כך", "מיתת", "השור"]) ∧
    (ownerLiable true true = true ∧ ownerLiable false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.OxAimedAtOneKillsAnother
