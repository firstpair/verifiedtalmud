import VerifiedTalmud.Catalog
/-! 8:1:4. A true flag marks a law that is itself derived. A derived law cannot teach another. The shared word carries the disqualification of the uncircumcised from one to the other. -/
namespace Talmud.UncircumcisedAndSacrifices
open Catalog

def words : List String := ["קֳדָשִׁים", "מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִים", "בְּעָרֵל.", "לְלַמֵּד", "מִן", "הַפֶּסַח", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁאֵין", "בּוֹ", "שְׁבִירַת", "הָעֶצֶם.", "וְלֹא", "מִן", "הַתְּרוּמָה", "שֶׁהוּא", "לֶמֶד", "מִן", "הַלֶּמֶד.", "הֲוֵי", "סוֹפָךְ", "לוֹמַר", "מִמֶּנּוּ", "וּמִמֶּנּוּ.", "מַה", "מִמֶּנּוּ", "שֶׁנֶּאֱמַר", "בַּפֶּסַח", "פּוֹסֶל", "בּוֹ", "אֵֶת", "הֶעָרֵל.", "אַף", "מִמֶּנּוּ", "שֶׁנֶּאֱמַר", "בַּקֳּדָשִׁים", "פּוֹסֶל", "בּוֹ", "אֶת", "הֶעָרֵל.", "קֳדָשִׁים", "מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִין", "לְאוֹנֵן.", "מִמֶּנּוּ", "מִמֶּנּוּ.", "מַה", "מִמֶּנּוּ", "שֶׁנֶּאֱמַר", "בְּמַעֲשֵׂר", "פּוֹסֶל", "בּוֹ", "אֶת", "הָאוֹנֵן.", "אַף", "מִמֶּנּוּ", "שֶׁנֶּאֱמַר", "בַּפֶּסַח", "פּוֹסֶל", "בּוֹ", "אֶת", "הָאוֹנֵן."]

abbrev maySource (derived : Bool) := !derived
abbrev sacrificeBars (pesachBars : Bool) := pesachBars

theorem textualCase (d : Bool) :
    ((words.drop 15).take 7 = ["וְלֹא", "מִן", "הַתְּרוּמָה", "שֶׁהוּא", "לֶמֶד", "מִן", "הַלֶּמֶד."]) ∧
    (maySource d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 8 = ["מַה", "מִמֶּנּוּ", "שֶׁנֶּאֱמַר", "בַּפֶּסַח", "פּוֹסֶל", "בּוֹ", "אֵֶת", "הֶעָרֵל."]) ∧
    (sacrificeBars p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UncircumcisedAndSacrifices
