import VerifiedTalmud.Catalog
/-! 7:11:5. Count days of Nisan from the day of the offering. Rabbi Yoḥanan’s objection supposes that a bone holding marrow may not be broken. The flag records marrow. -/
namespace Talmud.BonesBurnedOnSixteenth
open Catalog

def words : List String := ["מָתִיב", "רִבִּי", "יוֹחָנָן", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וְהָא", "תַנִּינָן.", "הָעֲצָמוֹת", "וְהַגִּידִים", "וְהַנּוֹתָר", "יִשָּרְפוּ", "בְשִׁשָּׁה", "עָשָׂר.", "וְיִקּוֹץ.", "מִפְּנֵי", "מוֹחַ.", "וְיַחֲלוֹץ", "בָּשָׂר", "מִן", "הָעֶצֶם.", "וְיִקּוֹץ.", "שֶׁלֹּא", "לְפַקֵּעַ", "תַּחַת", "הַבָּשָׂר."]

abbrev keepWhole (hasMarrow : Bool) := hasMarrow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 1 = ["לָקִישׁ."]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 6 = ["הָעֲצָמוֹת", "וְהַגִּידִים", "וְהַנּוֹתָר", "יִשָּרְפוּ", "בְשִׁשָּׁה", "עָשָׂר."]) ∧
    (d = 16 → d - 14 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 3 = ["וְיִקּוֹץ.", "מִפְּנֵי", "מוֹחַ."]) ∧
    (keepWhole m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BonesBurnedOnSixteenth
