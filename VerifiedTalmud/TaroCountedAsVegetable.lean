import VerifiedTalmud.Catalog
/-! 1:4:10. Count tithes, the sabbatical year, peah and first fruits. Rabbi Isaac ben Ḥaqolah, who joins in the ruling, has no catalog entry and is left unlinked. The first flag marks a law on the list. Vows alone still need inquiry. -/
namespace Talmud.TaroCountedAsVegetable
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "בֶּן", "חֲקוֹלָה", "וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "תְּרַוֵיהוֹן", "אָמְרִין", "קוּלְקָס", "לְיֶרֶק", "וּלְמַעַשְׂרוֹת", "וְלִשְׁבִיעִית", "וּלְפֵיאָה", "וּלְבִכּוּרִים", "וְלִנְדָרִים", "צְרִיכָה."]

abbrev settled (listed vowDoubt : Bool) := listed && !vowDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 4 = ["וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (t s p b : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 10).take 6 = ["קוּלְקָס", "לְיֶרֶק", "וּלְמַעַשְׂרוֹת", "וְלִשְׁבִיעִית", "וּלְפֵיאָה", "וּלְבִכּוּרִים"]) ∧
    (t = 1 → s = 1 → p = 1 → b = 1 → t + s + p + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l v : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 2 = ["וְלִנְדָרִים", "צְרִיכָה."]) ∧
    (settled l v = true ↔ l = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.TaroCountedAsVegetable
