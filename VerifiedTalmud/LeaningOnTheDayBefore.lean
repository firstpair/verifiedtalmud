import VerifiedTalmud.Catalog
/-! 2:4:1–2. The first flag selects the House of Hillel, the second says the offering is an elevation offering. The House of Shammai allow well-being offerings only, without leaning; the House of Hillel allow both, with leaning. The flags say the offering has a fixed time, that its time has passed, and that he leaned the day before. Everyone agrees that leaning the day before fails for the sufferer’s reparation offering, which has a fixed time, and succeeds for a voluntary offering; the next speaker adds that once the time passed the offering is like a voluntary one. Rebbi Ze‘ura is the catalog’s Rabbi Zeira. -/
namespace Talmud.LeaningOnTheDayBefore
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבִיאִין", "שְׁלָמִים", "וְאֵין", "סוֹמְכִין", "עֲלֵיהֶן", "אֲבָל", "לֹא", "עוֹלוֹת.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבִיאִין", "שְׁלָמִים", "וְעוֹלוֹת", "וְסוֹמְכִין", "עֲלֵיהֶן:"]
def paragraph2 : List String := ["הלכה:", "בֵּיִת", "שַׁמַּי", "אוֹמְרִים.", "הוּתְּרָה", "סְמִיכָה", "שֶׁלֹּא", "כְדַרְכָּהּ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "לֹא", "הוּתְּרָה", "סְמִיכָה", "שֶׁלֹּא", "כְדַרְכָּהּ.", "אֵי", "זוֹ", "הִיא", "שֶׁלֹּא", "כְדַרְכָּהּ.", "מֵאֶתְמוֹל.", "אָמַר", "רִבִּי", "זְעוּרָה.", "כָּל", "עַמָּא", "מוֹדֵיי", "בְּאָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו", "[מֵאֶתְמוֹל]", "לֹא", "יָצָא.", "שַׁלְמֵי", "נְדָבָה", "שֶׁסָּמַךְ", "עֲלֵיהֶן", "מֵאֶתְמוֹל", "יָצָא.", "מַה", "פְלִיגִין.", "בְּשַׁלְמֵי", "חֲגִיגָה.", "בֵּית", "שַׁמַּי", "עָבְדִין", "לוֹן", "כְּשַׁלְמֵי", "נְדָבָה.", "בֵּית", "הִלֵּל", "עָבְדִין", "לוֹן", "כְּאָשָׁם", "מְצוֹרָע.", "אָמַר", "רִבִּי", "יָסָי", "הֵן", "דַּאַתְּ", "אָמַר.", "אָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו", "מֵאֶתְמוֹל", "לֹא", "יָצָא.", "בִּזְמַנּוֹ.", "עִיבֵּר", "זְמַנּוֹ", "נַעֲשֶׂה", "כְּשַׁלְמֵי", "נְדָבָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayBring (hillelView burnt : Bool) := hillelView || !burnt
abbrev validLeaning (fixedTime timePassed dayBefore : Bool) := !dayBefore || !fixedTime || timePassed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 42).take 3 = ["אָמַר", "רִבִּי", "זְעוּרָה."]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 7 = ["מְבִיאִין", "שְׁלָמִים", "וְאֵין", "סוֹמְכִין", "עֲלֵיהֶן", "אֲבָל", "לֹא"]) ∧
    (mayBring h b = false ↔ h = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (f p d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 45).take 7 = ["כָּל", "עַמָּא", "מוֹדֵיי", "בְּאָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו"]) ∧
    (validLeaning f p d = false ↔ d = true ∧ f = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> cases d <;> decide

end Talmud.LeaningOnTheDayBefore
