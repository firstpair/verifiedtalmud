import VerifiedTalmud.Catalog
/-! 9b:10–13. The first flag marks that the rope snapped, the second that the object slipped from his hand; if the rope snapped he is exiled, and if it slipped he is presumed to have let go and is not exiled. Rabbi Shimon of the mishna is Rabbi Shimon bar Yoḥai. The first flag marks a snapped rope, the second that the killer was the victim’s enemy; the enemy is exiled and the friend, for whom it was beyond his control, is exempt. The second contradiction is resolved as a dispute between Rabbi and the Rabbis. -/
namespace Talmud.EnemyWhoseRopeSnapped
open Catalog

def paragraph10 : List String := ["רבי", "שמעון", "אומר", "יש", "שונא", "גולה", "וכו':", "תניא", "כיצד", "אמר", "רבי", "שמעון", "יש", "שונא", "גולה", "ויש", "שונא", "שאינו", "גולה", "נפסק", "גולה", "נשמט", "אינו", "גולה"]
def paragraph11 : List String := ["והתניא", "ר'", "שמעון", "אומר", "לעולם", "אינו", "גולה", "עד", "שישמט", "מחצלו", "מידו", "קשיא", "נפסק", "אנפסק", "קשיא", "נשמט", "אנשמט"]
def paragraph12 : List String := ["נפסק", "אנפסק", "לא", "קשיא", "הא", "באוהב", "והא", "בשונא"]
def paragraph13 : List String := ["נשמט", "אנשמט", "לא", "קשיא", "הא", "רבי", "והא", "רבנן:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev enemyExiled (ropeSnapped displaced : Bool) := ropeSnapped && !displaced
abbrev exiledOnSnap (ropeSnapped isEnemy : Bool) := ropeSnapped && isEnemy

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["אמר", "רבי", "שמעון"]) else
  if p = «rabi» then decide ((words.drop 51).take 4 = ["לא", "קשיא", "הא", "רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 19).take 5 = ["נפסק", "גולה", "נשמט", "אינו", "גולה"]) ∧
    (enemyExiled s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 45).take 4 = ["הא", "באוהב", "והא", "בשונא"]) ∧
    (exiledOnSnap true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EnemyWhoseRopeSnapped
