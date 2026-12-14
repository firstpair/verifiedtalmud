import VerifiedTalmud.Catalog
/-! 19b:16–19. Areas are in beit se’a. On Rabbi Yehuda’s view posts permit up to two beit se’a; a pen or courtyard with real walls is permitted at any size, such as five beit kor, written 150. Gaps are in thirds of a cubit: a wall’s breaches up to ten cubits, the gaps between posts up to thirteen and a third. -/
namespace Talmud.DoublePostsAndWalls
open Catalog

def paragraph16 : List String := ["ר'", "יהודה", "אומר", "בית", "סאתים", "מותר", "יותר", "מבית", "סאתים", "אסור", "אמרו", "לו", "לר'", "יהודה", "אי", "אתה", "מודה", "בדיר", "וסהר", "ומוקצה", "וחצר", "אפילו", "בת", "חמשת", "כורים", "ואפי'", "בת", "עשרה", "כורים", "שמותר"]
def paragraph17 : List String := ["אמר", "להן", "זו", "מחיצה", "ואלו", "פסין"]
def paragraph18 : List String := ["ואם", "איתא", "זו", "מחיצה", "וזו", "(היא)", "מחיצה", "מיבעי", "ליה"]
def paragraph19 : List String := ["הכי", "קאמר", "זו", "תורת", "מחיצה", "עליה", "ופרצותיה", "בעשר", "ואלו", "תורת", "פסין", "עליהן", "ופרצותיהן", "בשלש", "עשרה", "אמה", "ושליש"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev enclosurePermitted (areaBeitSeah : Nat) (isWall yehudaView : Bool) : Bool := isWall || !yehudaView || areaBeitSeah ≤ 2
abbrev maxGapThirds (isWall : Bool) : Nat := if isWall then 30 else 40

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["בית", "סאתים", "מותר", "יותר", "מבית", "סאתים", "אסור"]) ∧
    (enclosurePermitted 2 false true = true ∧ enclosurePermitted 3 false true = false ∧ enclosurePermitted 150 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 51).take 2 = ["ופרצותיה", "בעשר"] ∧
     (words.drop 57).take 5 = ["ופרצותיהן", "בשלש", "עשרה", "אמה", "ושליש"]) ∧
    (maxGapThirds true = 30 ∧ maxGapThirds false = 40 ∧ maxGapThirds false = 3 * 13 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoublePostsAndWalls
