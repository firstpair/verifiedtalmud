import VerifiedTalmud.Catalog
/-! 102a:13–14. The flags mark that the sticks collide and that each throws the other off. As with two such sticks, his strife made both sides fall. The flags mark that God lavished silver and gold and that Israel had to say “enough”. Moses pleads that this abundance caused them to make a golden god. -/
namespace Talmud.JeroboamLikeTwoSticks
open Catalog

def paragraph13 : List String := ["(מלכים", "ב", "יז,", "כא)", "וידח", "ירבעם", "(בן", "נבט)", "את", "ישראל", "מאחרי", "ה'", "והחטיאם", "חטאה", "גדולה", "אמר", "רבי", "חנין", "כשתי", "מקלות", "המתיזות", "זו", "את", "זו"]
def paragraph14 : List String := ["(דברים", "א,", "א)", "ודי", "זהב", "אמרו", "דבי", "ר'", "ינאי", "אמר", "משה", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "בשביל", "כסף", "וזהב", "שהשפעת", "להן", "לישראל", "עד", "שיאמרו", "דיי", "גרם", "להם", "לעשות", "להם", "אלהי", "זהב", "משל", "אין", "ארי", "דורס", "ונוהם", "מתוך", "קופה", "של", "תבן", "אלא", "מתוך", "קופה", "של", "בשר"]

def words : List String := paragraph13 ++ paragraph14
abbrev bothFall (sticksCollide eachThrowsOther : Bool) : Bool := sticksCollide && eachThrowsOther
abbrev goldCausedCalf (goldLavished saidEnough : Bool) : Bool := goldLavished && saidEnough

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 17).take 1 = ["חנין"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 5).take 1 = ["ירבעם"]) else
  if p = «moses» then decide ((words.drop 34).take 1 = ["משה"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 18).take 6 = ["כשתי", "מקלות", "המתיזות", "זו", "את", "זו"]) ∧
    (bothFall c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (g e : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 40).take 9 = ["בשביל", "כסף", "וזהב", "שהשפעת", "להן", "לישראל", "עד", "שיאמרו", "דיי"]) ∧
    (goldCausedCalf g e = true ↔ g = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

end Talmud.JeroboamLikeTwoSticks
