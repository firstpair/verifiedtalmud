import VerifiedTalmud.Catalog
/-! 1:2:7. The first flag says the festival expresses hatred, the second that the hatred is shown openly. The name is read as hidden hatred, like Esau’s hatred of Jacob. The flags record the reading through the verse about Esau and the Roman name “senate of Esau.” Either ties the festival to Esau. Rebbi Isaac ben Rebbi Eleazar is taken to be the catalog’s Rabbi Yitzḥak ben Elazar. -/
namespace Talmud.SaturnaliaAsHiddenHatred
open Catalog

def words : List String := ["סַטוּרנַלִיָיא.", "שִׂנְאָה", "טְמוּנָה.", "שׂוֹנֵא", "נוֹקֵם", "נוֹטֵר.", "הֵיךְ", "מַה", "דְּאַתְּ", "אָמַר", "וַיִּשְׂטֹם", "עֵשָׂו", "אֶת", "יַעֲקֹב.", "אָמַר", "רִבִּי", "יִצְחָק", "בֵּירִבִּי", "לָעְזָר.", "בְּרוֹמֶי", "צְוָוחִין", "לֵיהּ.", "סֶנַטוֹרִיֵיהּ", "דְּעֵשָׂו."]

abbrev hiddenHatred (hates actsOpenly : Bool) := hates && !actsOpenly
abbrev tiedToEsau (verseReading romanName : Bool) := verseReading || romanName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 14).take 5 = ["אָמַר", "רִבִּי", "יִצְחָק", "בֵּירִבִּי", "לָעְזָר."]) else
  if p = «esau» then decide ((words.drop 10).take 3 = ["וַיִּשְׂטֹם", "עֵשָׂו", "אֶת"]) else
  if p = «jacob» then decide ((words.drop 11).take 3 = ["עֵשָׂו", "אֶת", "יַעֲקֹב."]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 1).take 4 = ["שִׂנְאָה", "טְמוּנָה.", "שׂוֹנֵא", "נוֹקֵם"]) ∧
    (hiddenHatred h o = true ↔ h = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (v r : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «esau» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 19).take 2 = ["בְּרוֹמֶי", "צְוָוחִין"]) ∧
    (tiedToEsau v r = false ↔ v = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.SaturnaliaAsHiddenHatred
