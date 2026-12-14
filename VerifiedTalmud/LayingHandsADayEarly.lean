import VerifiedTalmud.Catalog
/-! 2:3:1–2. The flag marks a peace offering rather than a burnt offering. The Mishnah states the dispute on the festival. A true flag marks the guilt offering of a person healed of scale disease, a false flag a voluntary peace offering. Rabbi Zeora says all agree on these two. -/
namespace Talmud.LayingHandsADayEarly
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבִיאִים", "שְׁלָמִים", "וְאֵין", "סוֹמְכִין", "עֲלֵיהֶן", "אֲבָל", "לֹא", "עוֹלוֹת.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבִיאִין", "שְׁלָמִים", "וְעוֹלוֹת", "וְסוֹמְכִין", "עֲלֵיהֶן:"]
def paragraph2 : List String := ["הלכה:", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "הוּתְּרָה", "סְמִיכָה", "שֶׁלֹּא", "כְדַרְכָּהּ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "לֹא", "הוּתְּרָה", "סְמִיכָה", "שֶׁלֹּא", "כְדַרְכָּהּ.", "אֵי", "זוֹ", "הִיא", "סְמִיכָה", "שֶׁלֹּא", "כְדַרְכָּהּ.", "מֵאֶתְמוֹל.", "אָמַר", "רִבִּי", "זְעוּרָה.", "כָּל", "עַמָּא", "מוֹדֵיי", "בְּאָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו", "מֵאֶתְמוֹל", "לֹא", "יָצָא.", "שַׁלְמֵי", "נְדָבָה", "שֶׁסָּמַךְ", "עֲלֵיהֶן", "מֵאֶתְמוֹל", "יָצָא.", "מַה", "פְלִיגִין.", "בְּשַׁלְמֵי", "חֲגִיגָה.", "בֵּית", "שַׁמַּי", "עָבְדִין", "לוֹן", "כְּשַׁלְמֵי", "נְדָבָה.", "בֵּית", "הִלֵּל", "עָבְדִין", "לוֹן", "כְּאָשָׁם", "מְצוֹרָע.", "אָמַר", "רִבִּי", "יָסָא", "הֵן", "דַּתְּ", "אָמַר.", "אָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו", "מֵאֶתְמוֹל", "לֹא", "יָצָא.", "בִּזְמַנּוֹ.", "עִיבֵּר", "זְמַנּוֹ", "נַעֲשֶׂה", "כְּשַׁלְמֵי", "חֲגִיגָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev shammaiLays (_peace : Bool) := false
abbrev hillelLays (_peace : Bool) := true
abbrev earlyLayingValid (guiltOffering : Bool) := !guiltOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 45).take 1 = ["זְעוּרָה."]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 5 = ["מְבִיאִים", "שְׁלָמִים", "וְאֵין", "סוֹמְכִין", "עֲלֵיהֶן"] ∧
     (words.drop 15).take 5 = ["מְבִיאִין", "שְׁלָמִים", "וְעוֹלוֹת", "וְסוֹמְכִין", "עֲלֵיהֶן:"]) ∧
    (shammaiLays k ≠ hillelLays k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 49).take 7 = ["בְּאָשָׁם", "מְצוֹרָע", "שֶׁסָּמַךְ", "עָלָיו", "מֵאֶתְמוֹל", "לֹא", "יָצָא."] ∧
     (words.drop 56).take 6 = ["שַׁלְמֵי", "נְדָבָה", "שֶׁסָּמַךְ", "עֲלֵיהֶן", "מֵאֶתְמוֹל", "יָצָא."]) ∧
    (earlyLayingValid g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LayingHandsADayEarly
