import VerifiedTalmud.Catalog
/-! 3:3:4–6. Use the two fruit kinds in the teaching and normalize the inflected forms of the names. Compare the prescribed adornments for any two offerings within the stated pair. -/
namespace Talmud.FreshAdornmentsOfDriedFruit
open Catalog

def paragraph4 : List String := ["וַעֲטָרָה", "שֶׁלְזַיִת", "בְּרֹאשׁוֹ.", "שֶׁהוּא", "מִמִּין", "שִׁבְעָה."]
def paragraph5 : List String := ["תַּנֵּי", "מִי", "שֶׁהָיוּ", "בִּיכּוּרָיו", "גְּרוֹגְרוֹת", "הָיָה", "מְעַטְּרָן", "תְּאֵינִים.", "וְצִימּוּקִים", "הָיָה", "מְעַטְּרָן", "עֲנָבִים."]
def paragraph6 : List String := ["וְכִי", "יֵשׁ", "קָטוֹן", "וְגָדוֹל", "בִּירוּשָׁלֵם.", "אֶלָּא", "כֵינִי", "מַתְנִיתָא", "בְּאוֹכְלוֹסִין.", "לְפִי", "רוֹב", "נִכְנָסִין", "הָיוּ", "יוֹצְאִין."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
inductive Fruit where | fig | grape deriving DecidableEq
abbrev dried (f : Fruit) := if f = .fig then "גרוגרות" else "צימוקים"
abbrev wreath (f : Fruit) := if f = .fig then "תאינים" else "ענבים"

theorem textualCase (f : Fruit) :
    ((words.drop 7).take 7 = ["מִי", "שֶׁהָיוּ", "בִּיכּוּרָיו", "גְּרוֹגְרוֹת", "הָיָה", "מְעַטְּרָן", "תְּאֵינִים."] ∧
     (words.drop 14).take 4 = ["וְצִימּוּקִים", "הָיָה", "מְעַטְּרָן", "עֲנָבִים."]) ∧
    (wreath f = "תאינים" ↔ dried f = "גרוגרות") := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f g : Fruit) :
    ((words.drop 10).take 4 = ["גְּרוֹגְרוֹת", "הָיָה", "מְעַטְּרָן", "תְּאֵינִים."] ∧
     (words.drop 14).take 4 = ["וְצִימּוּקִים", "הָיָה", "מְעַטְּרָן", "עֲנָבִים."]) ∧
    (wreath f = wreath g ↔ dried f = dried g) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.FreshAdornmentsOfDriedFruit
