import VerifiedTalmud.Catalog
/-! 8:2:12. The first flag says he washed his hands in the morning, the second that he stipulated that the washing would serve the whole day. Rav says one who washed in the morning is not troubled again in the evening. Rebbi Avina told the donkey drivers to wash whenever they found water and stipulate for the whole day, so they need not wash again; without either they would have to. -/
namespace Talmud.WashingOnceForTheWholeDay
open Catalog

def words : List String := ["רַב", "אָמַר", "נָטַל", "יָדָיו", "בְּשַׁחֲרִית", "אֵין", "מַטְרִיחִין", "עָלָיו", "בֵּין", "הָעַרְבָּיִם.", "רִבִּי", "אֲבִינָא", "מְפַקֵּד", "לְחַמָרַיָּה", "הֵן", "דְּאַתּוּן", "מַשְׁכְּחִין", "מִיסְתְּהוֹן", "[מַיָא]", "נַסְבִּין", "יְדֵיכוּן", "וּמַתְנֵי", "עַל", "כָּל", "יוֹמָא."]

abbrev bothered (washedInMorning conditionedForDay : Bool) : Bool := !washedInMorning && !conditionedForDay

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רַב", "אָמַר", "נָטַל"]) else
  if p = «rabbi-avina» then decide ((words.drop 10).take 3 = ["רִבִּי", "אֲבִינָא", "מְפַקֵּד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 2).take 8 = ["נָטַל", "יָדָיו", "בְּשַׁחֲרִית", "אֵין", "מַטְרִיחִין", "עָלָיו", "בֵּין", "הָעַרְבָּיִם."]) ∧
    (bothered true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 19).take 6 = ["נַסְבִּין", "יְדֵיכוּן", "וּמַתְנֵי", "עַל", "כָּל", "יוֹמָא."]) ∧
    (bothered false true = false ∧ bothered false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WashingOnceForTheWholeDay
