import VerifiedTalmud.Catalog
/-! 53b:9–11. The first flag marks Reish Lakish’s view, the second a bone the size of a barley grain in the limb. Even without such a bone the verse includes the limb, so the nazirite shaves. A quarter-kav of bones, counted here as one quarter. For Rabbi Yoḥanan, without a barley-grain bone the nazirite does not shave. -/
namespace Talmud.LimbOfACorpseWithoutABone
open Catalog

def paragraph9 : List String := ["האי", "אבר", "מן", "המת", "היכי", "דמי", "אי", "דאית", "ביה", "עצם", "כשעורה", "מ\"ט", "דרבי", "יוחנן", "ואי", "דלית", "ביה", "עצם", "כשעורה", "מ\"ט", "דריש", "לקיש", "אמר", "לך", "ריש", "לקיש", "לעולם", "דלית", "ביה", "עצם", "כשעורה", "ואפ\"ה", "רחמנא", "רבייה"]
def paragraph10 : List String := ["דתניא", "(במדבר", "יט,", "טז)", "וכל", "אשר", "יגע", "על", "פני", "השדה", "בחלל", "חרב", "או", "במת", "על", "פני", "השדה", "זה", "המאהיל", "על", "פני", "המת", "בחלל", "זה", "אבר", "מן", "החי", "ויש", "לו", "להעלות", "ארוכה"]
def paragraph11 : List String := ["חרב", "ה\"ז", "כחלל", "או", "במת", "זה", "אבר", "הנחלל", "מן", "המת", "או", "בעצם", "אדם", "זה", "רובע", "עצמות", "או", "בקבר", "זה", "קבר", "סתום"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev naziriteShaves (lakish barleyBone : Bool) : Bool := barleyBone || lakish
abbrev boneQuarterKav : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["לעולם", "דלית", "ביה", "עצם", "כשעורה", "ואפ\"ה", "רחמנא", "רבייה"]) ∧
    (naziriteShaves true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 75).take 6 = ["או", "בעצם", "אדם", "זה", "רובע", "עצמות"]) ∧
    (boneQuarterKav = 1 ∧ naziriteShaves false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbOfACorpseWithoutABone
