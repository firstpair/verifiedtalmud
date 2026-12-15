import VerifiedTalmud.Catalog
/-! 9:1:6–7. The first flag says heave was sown, the second that it was sown intentionally. The Sages fined the intentional sower so that he would not profit even from the wooden parts. Rebbi Yose asked whether, when dedicated sheaves were switched, both poor Israelites and poor priests still collect: two classes of the poor. The Jerusalem Talmud’s Rebbi Yose is taken as rabbi-yose-b-zevida by the project’s convention; this identification is assumed. -/
namespace Talmud.HeavePloughedUnderAndSwitchedSheaves
open Catalog

def paragraph6 : List String := ["וּבְמֵזִיד", "יוּפַּךְ.", "קָנְסוּ", "בוֹ", "שֶׁלֹּא", "יֶיהֱנֶה", "בְקִיסְמִין."]
def paragraph7 : List String := ["רִבִּי", "יוֹסֵי", "בָּעֵי", "הִפְרִישׁ", "עֳומָרִין", "שֶׁלּוֹ", "וְנִתְחַלְּפוּ", "לוֹ", "אֲפִילוּ", "כֵן", "עֲנִיֵי", "יִשְׂרָאֵל", "וַעֲנִיֵי", "כֹהֲנִים", "מְלַקְּטִין."]

def words : List String := paragraph6 ++ paragraph7
abbrev mayKeepWood (sownHeave intentional : Bool) : Bool := !(sownHeave && intentional)
abbrev asker (p : Person) (poorClasses : Nat) : Bool := decide (p = «rabbi-yose-b-zevida») && poorClasses == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 2).take 4 = ["קָנְסוּ", "בוֹ", "שֶׁלֹּא", "יֶיהֱנֶה"]) ∧
    (mayKeepWood s i = false ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 7).take 8 = ["רִבִּי", "יוֹסֵי", "בָּעֵי", "הִפְרִישׁ", "עֳומָרִין", "שֶׁלּוֹ", "וְנִתְחַלְּפוּ", "לוֹ"]) ∧
    (asker «rabbi-yose-b-zevida» 2 = true ∧ asker «rabbi-yose-b-zevida» 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavePloughedUnderAndSwitchedSheaves
