import VerifiedTalmud.Catalog
/-! 4:4:6. The flag records that the part counts as a peel of the fruit. Other peels grow with the fruit. Here the peel lies below the fruit. -/
namespace Talmud.CaperPeelBelow
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר", "קַפָּרִס", "אָסוּר", "מִשּׁוּם", "קְּלִיפִּין.", "וְתַנֵּי", "כֵן", "וַעֲרַלְתֶּם", "עָרְלָתוֹ", "אֶת", "פִּרְיוֹ", "דָּבָר", "שֶׁהוּא", "עוֹרֵל", "אֶת", "פִּירְיוֹ.", "רַב", "מְפַקֵּד", "לְאִילֵּין", "דְּבֵי", "רַב", "אָתִי.", "רַב", "הַמְנוּנָא", "מְפַקֵּד", "לַחֲבֵרַיָיא", "תִי[הֲ]ווֹן", "מְפַקְּדִין", "לִנְשֵׁיכוֹן", "כַּד", "הִינּוּן", "כְּבָשִׁין", "הֲדָא", "קַפְּרִיתָא", "דִּיהֲווֹן", "מְרִימִין", "אִילֵּין", "בִּיטִיתָא.", "אָמַר", "רִבִּי", "בָּא", "אַסְבְּרִי", "רִבִּי", "זְעִירָא", "כָּל", "הַקְּלִיפִּין", "גְּדֵילוֹת", "עִם", "הַפֶּרִי", "וְזֶה", "פֶּרִי", "מִלְּמַעֲלָן", "וּקְלִיפִּין", "מִלְּמַטָּן."]

abbrev forbidden (isPeel : Bool) := isPeel
abbrev typical (peelBelow : Bool) := !peelBelow

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rav-zera» then decide ((words.drop 44).take 1 = ["זְעִירָא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 6 = ["שְׁמוּאֵל", "אָמַר", "קַפָּרִס", "אָסוּר", "מִשּׁוּם", "קְּלִיפִּין."]) ∧
    (forbidden p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 50).take 5 = ["וְזֶה", "פֶּרִי", "מִלְּמַעֲלָן", "וּקְלִיפִּין", "מִלְּמַטָּן."]) ∧
    (typical b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CaperPeelBelow
