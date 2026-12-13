import VerifiedTalmud.Catalog
/-! 2:7:3. Given the ruling on water, Rabbi Yishmael’s a fortiori argument needs its further premise precisely for a liquid that masks the taste. Rabbi Akiva’s inclusive reading is matched for both classes by the inference exactly when the water ruling and the stronger-case step both hold. -/
namespace Talmud.PaschalWaterInference
open Catalog

def words : List String := ["כָּתוּב", "וּבָשֵׁל", "מְבוּשָּׁל", "בַּמָּיִם.", "אֵין", "לִי", "אֶלָּא", "מַיִם.", "מְנַיִין", "לְרַבּוֹת", "שְׁאָר", "מַשְׁקִין.", "תַּלְמוּד", "לוֹמַר", "וּבָשֵׁל", "מְבוּשָּׁל", "[מִכָּל", "מָקוֹם.]", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "קַל", "וָחוֹמֶר.", "מָה", "אִם", "מַיִם", "שֶׁאֵינָן", "מְפִיגִין", "טַעֲמָן", "אַתְּ", "אָמַר.", "אָסוּר.", "שְׁאָר", "מַשְׁקִין", "שֶׂמְּפִיגִין", "טַעֲמָן", "לֹא", "כָל", "שֶׁכֵּן."]

def extensionByReason (waterRule masks stronger : Bool) := waterRule && (!masks || stronger)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 9 = ["מָה", "אִם", "מַיִם", "שֶׁאֵינָן", "מְפִיגִין", "טַעֲמָן", "אַתְּ", "אָמַר.", "אָסוּר."] ∧
     (words.drop 38).take 7 = ["שְׁאָר", "מַשְׁקִין", "שֶׂמְּפִיגִין", "טַעֲמָן", "לֹא", "כָל", "שֶׁכֵּן."]) ∧
    (extensionByReason true m true ≠ extensionByReason true m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 4 = ["מְנַיִין", "לְרַבּוֹת", "שְׁאָר", "מַשְׁקִין."] ∧
     (words.drop 18).take 6 = ["עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל."]) ∧
    ((extensionByReason w true s = true ∧ extensionByReason w false s = true) ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.PaschalWaterInference
