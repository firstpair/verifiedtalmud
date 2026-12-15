import VerifiedTalmud.Catalog
/-! 16:1:1. The anonymous Mishnah: if the co-wife left pregnant, the widow must suspect that a child was born and may not remarry or perform ḥalîṣah. The first flag marks a co-wife who left pregnant, the second Rebbi Joshua’s view (Rabbi Yehoshua ben Ḥananya). Rebbi Joshua says she need not suspect even then. The mother-in-law clause (“if she had a mother-in-law she need not suspect”) is modelled as a second rule: the first flag marks the mother-in-law, the second a co-wife. -/
namespace Talmud.CoWifeWhoLeftPregnant
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "שֶׁהָלַך", "בַּעֲלָהּ", "וְצָרָתָהּ", "לִמְדִינַת", "הַיָּם", "וּבָאוּ", "וְאָמְרוּ", "לָהּ", "מֵת", "בַּעֲלֵיךְ", "לֹא", "תִינָּשֵׂא", "וְלֹא", "תִתְיַיבֵּם", "עַד", "שֶׁתֵּדַע", "שֶׁמָּא", "מְעוּבֶּרֶת", "הִיא", "צָרָתָהּ.", "הָיְתָה", "לָהּ", "חָמוֹת", "אֵינָהּ", "חוֹשֶׁשֶׁת.", "יָצָאת", "מְלֵיאָה", "חוֹשֶׁשֶׁת.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "אֵינָהּ", "חוֹשֶׁשֶׁת."]

abbrev mustSuspect (coWifePregnant joshua : Bool) : Bool := coWifePregnant && !joshua
abbrev suspectWithMotherInLaw (motherInLaw : Bool) (coWife : Bool) : Bool := coWife && !motherInLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 2 = ["יָצָאת", "מְלֵיאָה"]) ∧
    (mustSuspect true false = true ∧ mustSuspect false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 30).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "אֵינָהּ"]) ∧
    (mustSuspect true true = false ∧ suspectWithMotherInLaw true c = false ∧ suspectWithMotherInLaw false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoWifeWhoLeftPregnant
