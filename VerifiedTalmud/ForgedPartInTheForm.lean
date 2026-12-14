import VerifiedTalmud.Catalog
/-! 7:2:3. The first flag says the essential part was written with the formulaic part. The second selects Rabbi Yehuda’s view. The Mishnah is explained according to Rabbi Yehuda, who disqualifies on account of the formulaic part. -/
namespace Talmud.ForgedPartInTheForm
open Catalog

def words : List String := ["נִיחָא", "לָעֵדִים", "וְחָתְמוּ", "לַסּוֹפֵר", "וְכָתַב.", "לֵית", "הָדָא", "פְלִיגָא", "עַל", "דְּרִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "כָּתַב", "טָּרְפּוֹ", "בַטּוֹפֶס", "כָּשֵׁר.", "פָּתַר", "לָהּ", "כְּרִבִּי", "יְהוּדָה.", "דְּרִבִּי", "יְהוּדָה", "פוֹסֵל", "בְּטוֹפְסִין."]

abbrev billValid (essentialInForm likeYehuda : Bool) := !(essentialInForm && likeYehuda)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 3 = ["דְּרִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["כְּרִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 4 = ["כָּתַב", "טָּרְפּוֹ", "בַטּוֹפֶס", "כָּשֵׁר."]) ∧
    (billValid t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 4 = ["דְּרִבִּי", "יְהוּדָה", "פוֹסֵל", "בְּטוֹפְסִין."]) ∧
    (billValid true y = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ForgedPartInTheForm
