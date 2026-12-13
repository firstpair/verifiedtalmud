import VerifiedTalmud.Catalog
/-! 2:6:1. The bridegroom’s exemption permits either choice under the duty alone. Rabban Gamliel’s recitation is therefore consistent with the exemption his students recall. Adding a personal resolve to recite narrows the choices allowed under the exemption precisely by excluding omission. -/
namespace Talmud.BridegroomReadsDespiteExemption
open Catalog

def words : List String := ["משנה:", "חָתָן", "פָּטוּר", "מִקִּרְיַת", "שְׁמַע", "לַיְלָה", "רִאשׁוֹן", "עַד", "מוֹצָאֵי", "שַׁבָּת", "אִם", "לֹא", "עָשָׂה", "מַעֲשֶׂה.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "שֶׁנָּשָׂא", "וְקָרָא", "לַיְלָה", "הָרִאשׁוֹן.", "אָמְרוּ", "לוֹ", "תַלְמִידָיו", "לִימַּדְתָּנוּ", "רַבֵּינוּ", "שֶׁחָתָן", "פָּטוּר.", "אָמַר", "לָהֶם", "אֵינִי", "שׁוֹמֵעַ", "לָכֶם", "לְבַטֵּל", "מִמֶּנִּי", "מַלְכוּת", "שָׁמַיִם", "אֲפִילוּ", "שָׁעָה", "אַחַת."]

def fulfills (required reads : Bool) := !required || reads

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 15).take 2 = ["בְרַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 4 = ["חָתָן", "פָּטוּר", "מִקִּרְיַת", "שְׁמַע"] ∧
     (words.drop 14).take 7 = ["מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "שֶׁנָּשָׂא", "וְקָרָא", "לַיְלָה", "הָרִאשׁוֹן."]) ∧
    (fulfills false r = true ∧ fulfills r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 24).take 4 = ["לִימַּדְתָּנוּ", "רַבֵּינוּ", "שֶׁחָתָן", "פָּטוּר."] ∧
     (words.drop 33).take 7 = ["לְבַטֵּל", "מִמֶּנִּי", "מַלְכוּת", "שָׁמַיִם", "אֲפִילוּ", "שָׁעָה", "אַחַת."]) ∧
    ((fulfills false r && r) ≠ fulfills false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BridegroomReadsDespiteExemption
