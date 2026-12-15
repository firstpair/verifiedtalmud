import VerifiedTalmud.Catalog
/-! 101a:5–8. First flag: his view; second: the rock is strong enough for the standard plan. For him everything depends on the rock. First flag: the niches are outside the entrance; second: they are cut vertically. Rabbi Yose son of Rabbi Ḥanina says they are made like a door bolt, so they are not trampled; Rabbi Yoḥanan’s objection follows. רבי יוסי ברבי חנינא is taken to be the Amora rabbi-yose-b-chanina. -/
namespace Talmud.BurialNichesLikeADoorBolt
open Catalog

def paragraph5 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "הכל", "לפי", "הסלע:"]
def paragraph6 : List String := ["גמ׳", "הני", "תרי", "להיכא", "שדי", "להו", "אי", "לבראי", "הא", "קמיתדשי", "להו", "ותו", "הא", "תנן", "חצר", "הקבר", "העומד", "בתוכו", "טהור"]
def paragraph7 : List String := ["אמר", "רבי", "יוסי", "ברבי", "חנינא", "דעביד", "להו", "כמין", "נגר"]
def paragraph8 : List String := ["והא", "אמר", "ר'", "יוחנן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev standardLayout (rashbagView strongRock : Bool) : Bool := !rashbagView || strongRock
abbrev trampled (outsideEntrance vertical : Bool) : Bool := outsideEntrance && !vertical

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 28).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["גמליאל", "אומר", "הכל", "לפי"]) ∧
    (standardLayout false s = true ∧ standardLayout true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 4 = ["דעביד", "להו", "כמין", "נגר"]) ∧
    (trampled true true = false ∧ trampled true false = true ∧ trampled false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BurialNichesLikeADoorBolt
