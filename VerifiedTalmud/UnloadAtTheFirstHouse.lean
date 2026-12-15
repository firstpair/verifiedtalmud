import VerifiedTalmud.Catalog
/-! 2:2:5. Rebbi Ḥalaphta ben Shaul: in the first house he encounters, house number 1. He also wants to stay overnight there. The first flag marks unloading, the second that it is the first house. -/
namespace Talmud.UnloadAtTheFirstHouse
open Catalog

def words : List String := ["תַּנִּי", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָָׁאוּל", "רוֹצֶה", "הוּא", "אָדָם", "לְפַלֵּחַ", "עֲסָקָיו", "בַּבַּיִת", "הָרִאשׁוֹן", "שֶׁהוּא", "פוֹגֵעַ", "וְלָלוּן", "שָׁם."]

abbrev firstHouse (encountered : Nat) : Bool := encountered == 1
abbrev staysOvernight (unloads first : Bool) : Bool := unloads && first

def inPassage (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 2).take 3 = ["חֲלַפְתָּא", "בֶּן", "שָָׁאוּל"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 8).take 4 = ["לְפַלֵּחַ", "עֲסָקָיו", "בַּבַּיִת", "הָרִאשׁוֹן"]) ∧
    (firstHouse 1 = true ∧ firstHouse 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 12).take 3 = ["שֶׁהוּא", "פוֹגֵעַ", "וְלָלוּן"]) ∧
    (staysOvernight true true = true ∧ staysOvernight u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnloadAtTheFirstHouse
