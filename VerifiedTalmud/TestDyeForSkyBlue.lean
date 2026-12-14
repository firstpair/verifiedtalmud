import VerifiedTalmud.Catalog
/-! 42b:10–12. The first flag records dyeing for the sake of the mitzva, the second that the dye came from a vessel used for testing. The wad fails the first and the eggshell’s dye fails the second. Three are listed. Rav Ashi explains that the unfitness of test dyeing and the need for dyeing for the mitzva are a ruling and its reason. -/
namespace Talmud.TestDyeForSkyBlue
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "אביי", "לרב", "שמואל", "בר", "רב", "יהודה", "הא", "תכילתא", "היכי", "צבעיתו", "לה", "אמר", "ליה", "מייתינן", "דם", "חלזון", "וסמנין", "ורמינן", "להו", "ביורה", "[ומרתחינן", "ליה]", "ושקלינא", "פורתא", "בביעתא", "וטעמינן", "להו", "באודרא", "ושדינן", "ליה", "לההוא", "ביעתא", "וקלינן", "ליה", "לאודרא"]
def paragraph11 : List String := ["שמע", "מינה", "תלת", "שמע", "מינה", "טעימה", "פסולה", "ושמע", "מינה", "דבעינן", "צביעה", "לשמה", "ושמע", "מינה", "טעימה", "פסלה"]
def paragraph12 : List String := ["היינו", "טעימה", "פסולה", "היינו", "צביעה", "לשמה", "אמר", "רב", "אשי", "מה", "טעם", "קאמר", "מה", "טעם", "טעימה", "פסולה", "משום", "דבעינן", "צביעה", "לשמה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fitForFringes (dyedForMitzva fromTestedVessel : Bool) := dyedForMitzva && !fromTestedVessel

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 3 = ["אביי", "לרב", "שמואל"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 4).take 4 = ["שמואל", "בר", "רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 59).take 4 = ["אמר", "רב", "אשי", "מה"]) else
  false

theorem textualCase (m v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 7 = ["ושדינן", "ליה", "לההוא", "ביעתא", "וקלינן", "ליה", "לאודרא"]) ∧
    (fitForFringes false v = false ∧ fitForFringes m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

theorem consequence (listed merged : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 3 = ["שמע", "מינה", "תלת"]) ∧
    (listed = 3 → merged = 1 → listed - merged = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TestDyeForSkyBlue
