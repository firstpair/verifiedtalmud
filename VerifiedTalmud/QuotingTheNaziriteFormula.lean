import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:2:2. Model the proposed inference from the school that counts the formula, on a reading that makes it the speaker’s own. The schools dispute the cow case. Extending the same criterion to the passerby is the hypothesis under test. Use study as a counterexample to counting every utterance, without deciding the question about the passerby. Rabbi Yehuda’s narrower reading of the cow as a conditional offering is kept outside the literal vow model. -/
namespace Talmud.QuotingTheNaziriteFormula
open Catalog

def words : List String := ["הלכה:", "אָמַר", "אָמְרָה", "פָרָה", "זוֹ", "כול׳.", "רָאָה", "גוֹי", "עוֹבֵר", "אָמַר.", "רְאוּ", "מָה", "אָמַר", "הַגּוֹי", "הַזֶּה.", "הֲרֵי", "זֶה", "נָזִיר.", "הֲוָה", "דָמַר.", "מֵאַחַר", "שֶׁאֵין", "גוֹיִם", "נוֹזְרִין", "נָזִיר.", "לֹא", "אָמַר.", "נִשְׁמְעִינָהּ", "מִן", "הָדָא.", "אָמַר.", "אָמְרָה", "פָרָה", "זֶה.", "כְּלוּם", "אָמַרְתָּ.", "אֶלָּא", "מִשּׁוּם", "שֶׁהוֹצִיא", "נְזִירוּת", "מִפִּיו.", "וָכָא", "שֶׁהוֹצִיא", "נְזִירוּת", "מִתּוֹךְ", "פִּיו.", "רָאָה", "יִשְׂרָאֵל", "עוֹבֵר", "אָמַר.", "רָאָה", "מָה", "אָמַר", "יִשְׂרָאֵל", "זֶה.", "הֲרֵי", "זֶה", "נָזִיר.", "לֹא", "אָמַר.", "מֵאַחַר", "שֶׁיִשְׂרָאֵל", "נוֹזְרִין", "נָזִיר.", "הֲוָה", "דָמַר", "אֲפִילוּ", "כֵן", "בְּנָזִיר", "אוֹ", "אֵינוֹ", "אֶלָּא", "כְשׁוֹנֶה", "דְבָרוֹ.", "כָּךְ", "אֶנִי", "אוֹמֵר.", "הָיָה", "קוֹרֵא", "בַתּוֹרָה", "וְהִזְכִּיר", "נָזִיר", "נָזִיק."]
def context2s2p1 : List String := ["משנה:", "אָמַר", "אָמְרָה", "פָרָה", "זוֹ", "הֲרֵינִי", "נְזִירָה", "אִם", "עוֹמֶדֶת", "אֲנִי.", "אָמַר", "הַדֶּלֶת", "הַזֶּה", "הֲרֵינִי", "נָזִיר", "אִם", "נִפְתָּח", "אֲנִי.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "נָזִיר", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינוֹ", "נָזִיר.", "אָמַר", "רִבִּי", "יְהוּדָה", "אַף", "כְּשֶׁאָמְרוּ", "בֵית", "שַׁמַּאי", "לֹא", "אָמְרוּ", "אֶלָּא", "בְאוֹמֵר", "הֲרֵי", "פָרָה", "זוֹ", "קָרְבָּן", "אִם", "עוֹמֶדֶת", "הִיא."]


inductive Speech where
  | cow | passerBy | reading
  deriving DecidableEq
def mentions : Speech → Bool := fun _ => true
def ownVow (literal permissive : Bool) (s : Speech) :=
  mentions s && literal && permissive && !decide (s = .reading)

def inPassage (p : Person) : Bool :=
  if p = «house-of-shammai» then decide ((context2s2p1.drop 18).take 4 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "נָזִיר"]) else
  if p = «house-of-hillel» then decide ((context2s2p1.drop 22).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינוֹ", "נָזִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context2s2p1.drop 27).take 3 = ["אָמַר", "רִבִּי", "יְהוּדָה"]) else
  false

theorem speakersOwnVoice (s b : Bool) :
    (inPassage «house-of-shammai» = true ∧
     inPassage «house-of-hillel» = true ∧
     (words.drop 31).take 3 = ["אָמְרָה", "פָרָה", "זֶה."] ∧
     (words.drop 36).take 5 = ["אֶלָּא", "מִשּׁוּם", "שֶׁהוֹצִיא", "נְזִירוּת", "מִפִּיו."] ∧
     (words.drop 41).take 5 = ["וָכָא", "שֶׁהוֹצִיא", "נְזִירוּת", "מִתּוֹךְ", "פִּיו."]) ∧
    (ownVow s b .cow = ownVow s b .passerBy ∧ (ownVow s true .cow ≠ ownVow s false .cow ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem counterexampleFromReading :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context2s2p1.drop 38).take 7 = ["הֲרֵי", "פָרָה", "זוֹ", "קָרְבָּן", "אִם", "עוֹמֶדֶת", "הִיא."] ∧
     (words.drop 69).take 5 = ["אוֹ", "אֵינוֹ", "אֶלָּא", "כְשׁוֹנֶה", "דְבָרוֹ."] ∧
     (words.drop 77).take 6 = ["הָיָה", "קוֹרֵא", "בַתּוֹרָה", "וְהִזְכִּיר", "נָזִיר", "נָזִיק."]) ∧
    (mentions .reading = mentions .cow ∧ ownVow true true .reading ≠ ownVow true true .cow ∧ ownVow false true .cow = ownVow true true .reading) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuotingTheNaziriteFormula
