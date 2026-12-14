import VerifiedTalmud.Catalog
/-! 4:4:6. View 1 is the House of Shammai, view 2 Rabbi Eliezer and view 3 the others. The paragraph spells the name Liezer and then Elazar; both are read as Rabbi Eliezer ben Hyrcanus, as the English does. It is sanctified as a mixture of heave and ordinary produce. -/
namespace Talmud.EliezerLikeTheHouseOfShammai
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אַתְיָא", "דְּרִבִּי", "לִיעֶזֶר", "כְּבֵית", "שַׁמַּאי", "כְּמָה", "דְבֵית", "שַׁמַּאי", "אָמְרִין", "קִדְּשׁוּ", "מְדוּמָעִין.", "כֵּן", "רִבִּי", "אֱלִעֶזֶר", "אוֹמֵר", "קִדְּשׁוּ", "מְדוּמָעִין."]

abbrev mixedHoly (view : Nat) (exceeded : Bool) := exceeded && (view == 1 || view == 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 6).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["דְּרִבִּי", "לִיעֶזֶר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 5 = ["אַתְיָא", "דְּרִבִּי", "לִיעֶזֶר", "כְּבֵית", "שַׁמַּאי"]) ∧
    (mixedHoly 1 x = mixedHoly 2 x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 6 = ["כְּמָה", "דְבֵית", "שַׁמַּאי", "אָמְרִין", "קִדְּשׁוּ", "מְדוּמָעִין."]) ∧
    (mixedHoly 1 true = true ∧ mixedHoly 2 true = true ∧ mixedHoly 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerLikeTheHouseOfShammai
