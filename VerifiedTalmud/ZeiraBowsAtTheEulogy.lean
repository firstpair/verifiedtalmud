import VerifiedTalmud.Catalog
/-! 3:1:27. The flags mark that he is alive and that he takes death to heart. Rebbi Zeira bent down during a eulogy. Same flags. Let the living take it to heart: being alive, he bows when he takes it to heart. -/
namespace Talmud.ZeiraBowsAtTheEulogy
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "שְׁרָע", "בְּדִיבּוּרָא", "אָתוּן", "בְעַיָין", "מִיזְקְפָנֵיהּ", "וְאַשְׁכְּחוּנֵיהּ", "אִיעָנֵי.", "אָמְרוּ", "לֵיהּ", "מַהוּ", "כֵן", "אָמַר", "לוֹן", "לָכֵן", "דְּאָתִינָן", "עַל", "שֵׁם", "וְהַחַי", "יִתֵּן", "אֶל", "לִבּוֹ."]

abbrev bows (alive takesToHeart : Bool) : Bool := alive && takesToHeart

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 4 = ["רִבִּי", "זְעִירָא", "שְׁרָע", "בְּדִיבּוּרָא"]) ∧
    (bows a t = true → a = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 19).take 4 = ["וְהַחַי", "יִתֵּן", "אֶל", "לִבּוֹ."]) ∧
    (bows true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ZeiraBowsAtTheEulogy
