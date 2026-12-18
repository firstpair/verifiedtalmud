import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:3:3. The exposition links Boaz’s marriage to Ruth with the exclusion of women from the restriction on Moabites and Ammonites.
MODEL: Fix Ruth’s origin and sex. Distinguish removing this restriction from establishing permission in the presence of unrelated obstacles.
-/
namespace Talmud.BoazMarriageReading
open Catalog

def test (v : Person) (wife : Person) (femaleException otherBar admitted : Prop) := v=«boaz» ∧ wife=«ruth» ∧ (admitted ↔ femaleException ∧ ¬otherBar)

def attribution3 : List String := ["כְּתִיב", "וְשַׁחֲרַיִם", "הוֹלִיד", "בִּשְׂדֵי", "מוֹאָב", "מִן", "שִׁלְחֹ", "אוֹתָם", "חוּשִׁים", "וְאֶת", "בַּעֲרָה", "נָשָׁיו.", "שַׁחֲרַיִם", "זֶה", "בּוֹעַז", "שֶׁהָיָה", "מְשׁוּחְרָר", "מִן", "הָעֲוֹנוֹת.", "הוֹלִיד", "בִּשְׂדֵה", "מוֹאָב", "שֶׁנָּשָׂא", "אֶת", "רוּת", "הַמּוֹאָבִיָּה.", "מִן", "שִׁלְחֹ", "אוֹתָם", "שֶׁהָיָה", "מִשִּׁבְטוֹ", "שֶׁלִּיהוּדָה.", "דִּכְתִיב", "בֵּיהּ", "וְאֶת", "יְהוּדָה", "שָׁלַח", "לְפָנָיו", "וגו׳.", "חוּשִׁים", "וְאֶת", "בַּעֲרָה", "נָשָׁיו.", "וְכִי", "יֵשׁ", "לָךְ", "אָדָם", "שָׁהוּא", "מוֹלִיד", "אֶת", "נָשָׁיו.", "אֶלָּא", "שֶׁחָשׁ", "כְּנָמֵר", "וּבִיאֵר", "אֶת", "הָהֲלָכָה.", "וַיּוֹלֶד", "מִן", "חוֹדֶשּׁ", "אִשְׁתּוֹ.", "לֹא", "צוֹרְכָה", "דִלֹא", "וַיּוֹלֶד", "מִן", "בַּעֲרָה", "נָשָׁיו.", "אֶלָּא", "עַל", "יָדֶיהָ", "נִתְחַדְּשָׁה", "הֲלָכָה.", "עַמּוֹנִי", "וְלֹא", "עַמּוֹנִית.", "מוֹאָבִי", "וְלֹא", "מוֹאָבִית."]

def participant (p : Person) : Bool :=
  if p = «shaharaim» then decide ((attribution3.drop 12).take 3 = ["שַׁחֲרַיִם", "זֶה", "בּוֹעַז"]) else
  if p = «hushim-wife-of-shaharaim» then decide ((attribution3.drop 7).take 2 = ["אוֹתָם", "חוּשִׁים"]) else
  if p = «baarah» then decide ((attribution3.drop 7).take 4 = ["אוֹתָם", "חוּשִׁים", "וְאֶת", "בַּעֲרָה"]) else
  if p = «judah» then decide ((attribution3.drop 34).take 2 = ["וְאֶת", "יְהוּדָה"]) else
  if p = «hodesh-wife-of-shaharaim» then decide ((attribution3.drop 59).take 2 = ["חוֹדֶשּׁ", "אִשְׁתּוֹ."]) else
  false

theorem criterion (e o : Prop) :
    (participant «shaharaim» = true ∧
     participant «hushim-wife-of-shaharaim» = true ∧
     participant «baarah» = true ∧
     participant «judah» = true ∧
     participant «hodesh-wife-of-shaharaim» = true) ∧
    (test «boaz» «ruth» e o True ↔ e ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«boaz»,«ruth»] at * <;> grind

theorem boundary (o a : Prop) :
    (participant «shaharaim» = true ∧
     participant «hushim-wife-of-shaharaim» = true ∧
     participant «baarah» = true ∧
     participant «judah» = true ∧
     participant «hodesh-wife-of-shaharaim» = true) ∧
    (test «boaz» «ruth» False o a ∧ test «boaz» «ruth» True o a ↔ o ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«boaz»,«ruth»] at * <;> grind

end Talmud.BoazMarriageReading
