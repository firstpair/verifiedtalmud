import VerifiedTalmud.Catalog
/-! 7:1:4. Days of the vow are counted; the reading “thirty days” includes the thirtieth day, as Rav holds, while “up to thirty” stops before it, as Shmuel holds. For any vow shorter than thirty days both readings agree. -/
namespace Talmud.ThirtyDaysOrUpToThirty
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "שְׁלֹשִׁים", "יוֹם.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "עַד", "שְׁלֹשִׁים.", "מָאן", "דָּמַר.", "שְׁלֹשִׁים.", "מְסַיּיֵעַ", "לְרַב.", "וּמָאן", "דָּמַר.", "עַד", "שְׁלֹשִׁים.", "מְסַיּיֵעַ", "לִשְׁמוּאֵל."]

abbrev withinRav (d limit : Nat) : Prop := d ≤ limit
abbrev withinSh (d limit : Nat) : Prop := d < limit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 2 = ["מְסַיּיֵעַ", "לְרַב."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["מְסַיּיֵעַ", "לִשְׁמוּאֵל."]) else
  false

theorem textualCase (l : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 5 = ["מָאן", "דָּמַר.", "שְׁלֹשִׁים.", "מְסַיּיֵעַ", "לְרַב."]) ∧
    (l = 30 → withinRav l l ∧ ¬ withinSh l l) := by
  refine ⟨by decide, ?_⟩
  unfold withinRav withinSh
  omega

theorem consequence (l d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 6 = ["וּמָאן", "דָּמַר.", "עַד", "שְׁלֹשִׁים.", "מְסַיּיֵעַ", "לִשְׁמוּאֵל."]) ∧
    (l = 30 → d < l → withinSh d l ∧ withinRav d l) := by
  refine ⟨by decide, ?_⟩
  unfold withinRav withinSh
  omega

end Talmud.ThirtyDaysOrUpToThirty
