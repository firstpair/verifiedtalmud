import VerifiedTalmud.Catalog
/-! 50b:13–15. Rav Sheshet proposed Aaron’s ram. Distinguish the particular substitute of a sin offering, which dies, from a class of substitutes that includes a weekday candidate. The latter claim requires only one witness. Test the conjunction of sanctity taking effect despite permanent blemish and no release for shearing or work. Both firstborn and tithe share the substitute’s property, defeating a universal contrast. -/
namespace Talmud.GenericSubstitutionAndSpecificOffering
open Catalog

def paragraph13 : List String := ["לא", "לעולם", "פרו", "ומאי", "תמורה", "שם", "תמורה"]
def paragraph14 : List String := ["אי", "הכי", "זבח", "נמי", "שם", "זבח", "שם", "זבח", "לא", "קתני"]
def paragraph15 : List String := ["ממאי", "מדקתני", "חומר", "בתמורה", "שהתמורה", "חלה", "על", "בעל", "מום", "קבוע", "ואינה", "יוצאה", "לחולין", "ליגזז", "וליעבד", "ואי", "סלקא", "דעתך", "מאי", "זבח", "שם", "זבח", "והא", "איכא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def context50bp11 : List String := ["אמר", "רב", "ששת", "לא", "באילו", "של", "אהרן"]
def context50bp12 : List String := ["הכי", "נמי", "מסתברא", "דאי", "סלקא", "דעתך", "דפרו", "תמורה", "דפר", "שבת", "וטומאה", "הוא", "דלא", "דחיא", "הא", "בחול", "מקריב", "קרבה", "הא", "תמורת", "חטאת", "היא", "ותמורת", "חטאת", "למיתה", "אזלא"]
def context51ap1 : List String := ["בכור", "ומעשר", "דחלין", "על", "בעל", "מום", "קבוע", "ואין", "יוצאין", "לחולין", "ליגזז", "וליעבד", "אלא", "שם", "זבח", "לא", "קתני"]
inductive Kind where
  | ordinary | firstborn | tithe | substitute
  deriving DecidableEq
def takesAndStays (k : Kind) := k != .ordinary
def weekday (sinSubstitute : Bool) := !sinSubstitute
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context50bp11.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «aaron» then decide ((context50bp11.drop 6).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 7 = ["לא", "לעולם", "פרו", "ומאי", "תמורה", "שם", "תמורה"]) ∧
    (((context50bp12.drop 18).take 4 = ["הא", "תמורת", "חטאת", "היא"]) ∧ (weekday true = false ∧ weekday false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["זבח", "נמי", "שם", "זבח", "שם", "זבח", "לא", "קתני"] ∧
     (words.drop 21).take 11 = ["שהתמורה", "חלה", "על", "בעל", "מום", "קבוע", "ואינה", "יוצאה", "לחולין", "ליגזז", "וליעבד"]) ∧
    (((context51ap1.drop 0).take 12 = ["בכור", "ומעשר", "דחלין", "על", "בעל", "מום", "קבוע", "ואין", "יוצאין", "לחולין", "ליגזז", "וליעבד"]) ∧ (takesAndStays .ordinary ≠ takesAndStays .substitute ∧ takesAndStays .firstborn = takesAndStays .substitute ∧ takesAndStays .tithe = takesAndStays .substitute)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GenericSubstitutionAndSpecificOffering
