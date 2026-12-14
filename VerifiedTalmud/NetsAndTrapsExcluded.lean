import VerifiedTalmud.Catalog
/-! 13:5:3. The flags mark an animal held in a net and one held in a trap. Ponds, the permitted source, are the case with both flags false. Rav’s permission for a dammed river is a further case in the paragraph and is not classed here as a net or a trap. -/
namespace Talmud.NetsAndTrapsExcluded
open Catalog

def words : List String := ["שׁוֹחְטִין", "מִן", "הַנְּגָרִין.", "אֵין", "שׁוֹחְטִין", "לֹא", "מִן", "הַמִּכְמוֹרוֹת", "וְלֹא", "מִן", "הַמְצוּדוֹת.", "רִבִּי", "יוֹסֵי", "בַּר", "בּוּן", "בְּשֵׁם", "רִבִּי", "אִמִּי.", "מְצַדְתָּא", "דְּשִׁיתַּאי.", "שְׁמוּאֵל.", "צַד", "הוּא", "בְפִיתָם.", "רַב", "אָמַר.", "סִכְרָא", "דִנְהָרָא", "שָׁרֵי.", "אָמַר", "רִבִּי", "יוּדָן.", "כְּהַהִיא", "דְטַסִּים."]

abbrev permitted (fromNet fromTrap : Bool) := !fromNet && !fromTrap

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 12).take 3 = ["יוֹסֵי", "בַּר", "בּוּן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 17).take 1 = ["אִמִּי."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yudan» then decide ((words.drop 31).take 1 = ["יוּדָן."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 3).take 8 = ["אֵין", "שׁוֹחְטִין", "לֹא", "מִן", "הַמִּכְמוֹרוֹת", "וְלֹא", "מִן", "הַמְצוּדוֹת."]) ∧
    (permitted a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 26).take 3 = ["סִכְרָא", "דִנְהָרָא", "שָׁרֵי."]) ∧
    (permitted a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NetsAndTrapsExcluded
