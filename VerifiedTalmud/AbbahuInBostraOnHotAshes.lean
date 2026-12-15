import VerifiedTalmud.Catalog
/-! 3:1:5. The setup counts the stones placed over a vessel of hot ashes. He fills a vessel with hot ashes and puts three stones on it. Three stones go on the ashes, and the pot on them; without the ashes or with another number the instruction is not followed. -/
namespace Talmud.AbbahuInBostraOnHotAshes
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "הוֹרֵי", "בְבוּצְרָה.", "מְמַלֶּא", "גַצְרְא", "רְמַח", "וּמִיתָּן", "תְּלָתָא", "כֵיפִין", "וּמִירְמֵי", "עֲלֵיהוֹן."]

abbrev allowedSetup (stones : Nat) (ashesBelow : Bool) : Bool := ashesBelow && stones == 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 3 = ["מְמַלֶּא", "גַצְרְא", "רְמַח"]) ∧
    (allowedSetup 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 7).take 3 = ["וּמִיתָּן", "תְּלָתָא", "כֵיפִין"]) ∧
    (allowedSetup 3 a = a ∧ allowedSetup 2 true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbbahuInBostraOnHotAshes
