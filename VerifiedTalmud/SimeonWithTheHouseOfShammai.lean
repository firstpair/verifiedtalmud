import VerifiedTalmud.Catalog
/-! 3:3:2. The first flag selects the House of Shammai, the second Rebbi Simeon (the Tanna Simeon bar Yoḥai, as in the Mishnah). The House of Shammai say it is sanctified as dema‘. Both hold it sanctified as dema‘; only on neither view is it not. -/
namespace Talmud.SimeonWithTheHouseOfShammai
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אַתְיָיא", "דְּרִבִּי", "שִׁמְעוֹן", "כְּבֵית", "שַׁמַּאי", "דְּבֵית", "שַׁמַּאי", "אָמְרִין", "קִדְּשׁוּ", "מְדוּמָעִין.", "כֵּן", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "קִדְּשׁוּ", "מְדוּמָעִין."]

abbrev sanctifiedAsDema (shammai simeon : Bool) : Bool := shammai || simeon

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["דְּבֵית", "שַׁמַּאי", "אָמְרִין", "קִדְּשׁוּ", "מְדוּמָעִין."]) ∧
    (sanctifiedAsDema true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 6 = ["כֵּן", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "קִדְּשׁוּ", "מְדוּמָעִין."]) ∧
    (sanctifiedAsDema a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SimeonWithTheHouseOfShammai
