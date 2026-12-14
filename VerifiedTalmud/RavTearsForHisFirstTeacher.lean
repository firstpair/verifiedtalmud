import VerifiedTalmud.Catalog
/-! 2:11:3. The first flag marks one who taught him anything, the second Rebbi Meir’s view that any teacher counts. Rav followed Rebbi Meir. The flags are as before. Hearing that the man who first opened his mouth had died, Rav tore his garment for him. -/
namespace Talmud.RavTearsForHisFirstTeacher
open Catalog

def words : List String := ["רַב", "כְּרִבִּי", "מֵאִיר.", "חַד", "בַּר", "נַשׁ", "פָּתַח", "פּוּמֵיהּ", "דְּרַב.", "וּשְׁמַע", "דִּדְמָךְ", "וּבְזַע", "עֲלוֹי."]

abbrev tearsFor (taughtHim meirView : Bool) : Bool := taughtHim && meirView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "כְּרִבִּי"]) else
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["כְּרִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["רַב", "כְּרִבִּי", "מֵאִיר."]) ∧
    (tearsFor t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 4 = ["וּשְׁמַע", "דִּדְמָךְ", "וּבְזַע", "עֲלוֹי."]) ∧
    (tearsFor true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavTearsForHisFirstTeacher
