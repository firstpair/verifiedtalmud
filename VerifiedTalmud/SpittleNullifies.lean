import VerifiedTalmud.Catalog
/-! 3:5:11. A true flag means it was covered with spittle. The rule is stated for a minimal amount only. He spat on it. Rabbi Zeira’s remark that follows is not modeled. -/
namespace Talmud.SpittleNullifies
open Catalog

def words : List String := ["רִבִּי", "בִנְיָמִן", "בַּר", "יֶפֶת", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "צוֹאָה", "כָּל", "שֶׁהִיא", "מְבַטְּלָהּ", "בְּרוֹק.", "רִבִּי", "זְעוּרָא", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "הֲווּ", "יָתְבִין", "חָמִין", "צוֹאָתָה.", "קָם", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "רָקַק", "עַלָּהּ.", "אֲמַר", "לֵיהּ", "רִבִּי", "זְעוּרָא", "מִן", "יַמָּא", "לְטֵיגְנָא."]

abbrev nullified (spat : Bool) := spat

def inPassage (p : Person) : Bool :=
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 1).take 3 = ["בִנְיָמִן", "בַּר", "יֶפֶת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוֹחָנָן"]) else
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זְעוּרָא"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 15).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     (words.drop 7).take 5 = ["צוֹאָה", "כָּל", "שֶׁהִיא", "מְבַטְּלָהּ", "בְּרוֹק."]) ∧
    (nullified s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     (words.drop 22).take 7 = ["קָם", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "רָקַק", "עַלָּהּ."]) ∧
    (nullified true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpittleNullifies
