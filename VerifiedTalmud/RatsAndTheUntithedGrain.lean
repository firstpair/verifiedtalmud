import VerifiedTalmud.Catalog
/-! 1:3:8. The first flag marks grain not put in order, i.e. untithed; the second marks the townspeople’s guarantee to tithe, after which, in the English, the losses stopped. The first flag marks his decree, the second the rats of the place; together they gathered and began to whistle. -/
namespace Talmud.RatsAndTheUntithedGrain
open Catalog

def words : List String := ["רִבִּי", "פִינְחָס", "בֶּן", "יָאִיר", "אֲזַל", "לְחַד", "אֲתַר", "אֲתוּן", "לְגַבֵּיהּ", "אָמְרוּ", "לֵיהּ", "עַכְבָּרָיָא", "אֲכַל", "עִיבּוּרָן.", "גָּזַר", "עֲלֵיהוֹן", "וְצַמְתּוּן", "שָׁרוּן", "מְצַפְצְפִין", "אֲמַר", "לוֹן", "יָדְעִין", "אַתּוּן", "מַה", "אִינּוּן", "אָמְרִין", "אָמְרוּ", "לֵיהּ", "לָא.", "אֲמַר", "לוֹן", "אָמְרִן", "דְּלָא", "מְתַקְּנָא.", "אָמְרוּ", "לֵיהּ", "עוֹרְבָן", "וְעָרְבוֹן", "וְלָא", "אַנְכּוּן."]

abbrev ratsEat (untithed guaranteed : Bool) := untithed && !guaranteed
abbrev gathered (decreed ratsPresent : Bool) := decreed && ratsPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas-b-yair» then decide ((words.drop 0).take 4 = ["רִבִּי", "פִינְחָס", "בֶּן", "יָאִיר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 29).take 5 = ["אֲמַר", "לוֹן", "אָמְרִן", "דְּלָא", "מְתַקְּנָא."]) ∧
    (ratsEat true false = true ∧ ratsEat true true = false ∧ ratsEat false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 14).take 5 = ["גָּזַר", "עֲלֵיהוֹן", "וְצַמְתּוּן", "שָׁרוּן", "מְצַפְצְפִין"]) ∧
    (gathered true true = true ∧ gathered false r = false ∧ gathered d false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.RatsAndTheUntithedGrain
