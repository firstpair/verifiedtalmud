import VerifiedTalmud.Catalog
/-! 2:3:6. The first input selects Rabbi Yehuda’s view; the Sages count the two as one kind. Each side keeps to its view in the Mishnah of Kilayim. -/
namespace Talmud.MelonAndCucumber
open Catalog

def words : List String := ["הַקִּישּׁוּת", "וְהַמְּלַפֶּפּוֹן", "מִין", "אֶחָד.", "רִבִּי", "יוּדָה", "אָמַר", "שְׁנֵי", "מִינִין.", "רִבִּי", "יוּדָה", "כְדַעְתֵּיהּ", "וְרַבָּנִין", "כְּדַעְתֵּין", "דְּתַנִּינָן", "תַּמָּן.", "הַקִּישּׁוּת", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כִּלְאַיִם."]

abbrev kindsCounted (yehuda : Bool) (species : Nat) : Nat := if yehuda then species else 1
abbrev kilayim (yehuda sownTogether : Bool) := yehuda && sownTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["רִבִּי", "יוּדָה", "אָמַר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["הַקִּישּׁוּת", "וְהַמְּלַפֶּפּוֹן", "מִין"]) ∧
    (kindsCounted true 2 = 2 ∧ kindsCounted false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["הַקִּישּׁוּת", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה"]) ∧
    (kilayim y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MelonAndCucumber
