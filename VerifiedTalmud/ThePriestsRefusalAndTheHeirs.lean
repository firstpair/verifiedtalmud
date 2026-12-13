import VerifiedTalmud.Catalog
/-! 8:7:3. Represent the initial intention as known acceptance, known refusal or unknown. Rabbi Ila’s analysis confines the disagreement over the heirs to unknown intention. If Rabban Shimon ben Gamliel and the Sages give the estate to the heirs alike, the initial refusal was clear. Their opposing presumptions alone cannot produce that agreement. -/
namespace Talmud.ThePriestsRefusalAndTheHeirs
open Catalog

def words : List String := ["הָאוֹמֵר.", "יִינָתְנוּ", "נְכָסַיי", "לִפְלוֹנִי.", "וְהוּא", "כֹהֶן", "וְהָיוּ", "שָׁם", "עֲבָדִים.", "אַף", "עַל", "פִּי", "שֶׁאָמַר.", "אֵי", "אֶיפְשִׁי", "בָהֶן.", "יֹאכְלוּ", "עֲבָדָיו", "בַּתְּרוּמָה.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "מִכֵּיוָן", "שֶׁאָמַר.", "אֵי", "אֶיפְשִׁי", "בָהֶן.", "זָכוּ", "בָהֶן", "הַיּוֹרְשִׁין.", "אָמַר", "רִבִּי", "לָא.", "בִּסְתָם", "חֲלוּקִין.", "מָה", "נָן", "קַיָימִין.", "אִם", "דָּבָר", "בָּרִיא", "שֶׁרוֹצֶה", "בָהֶן", "כָּל", "עַמָּא", "מוֹדוּ", "שֶׁיֹּאכְלוּ", "עֲבָדָיו", "בַּתְּרוּמָה.", "וְאִם", "דָּבָר", "בָּרִיא", "שֶׁאֵינוֹ", "רוֹצֶה", "בָּהֶן", "כָּל", "עַמָּא", "מוֹדוּ", "שֶׁזָּכוּ", "בָהֶן", "הַיּוֹרְשִׁין.", "אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּסְתָם.", "וְרַבָּנִין", "סָבְרִין.", "מִשָּׁעָה", "רִאשׁוֹנָה", "הָיָה", "רוֹצֶה", "בָהֶן", "וְעַכְשָׁיו", "חָזַר", "בּוֹ.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "מְכֵּיוָן", "שֶׁאָמַר.", "אֵי", "אֶיפְשִׁי.", "זָכוּ", "בָהֶן", "הַיּוֹרְשִׁין."]

def heirs (clearAcceptance : Option Bool) (gamliel : Bool) := !(clearAcceptance.getD (!gamliel))

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 33).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (e : Option Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 40).take 5 = ["אִם", "דָּבָר", "בָּרִיא", "שֶׁרוֹצֶה", "בָהֶן"] ∧
     (words.drop 51).take 6 = ["וְאִם", "דָּבָר", "בָּרִיא", "שֶׁאֵינוֹ", "רוֹצֶה", "בָּהֶן"] ∧
     (words.drop 63).take 5 = ["אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּסְתָם."]) ∧
    (heirs e true ≠ heirs e false ↔ e = none) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [heirs]

theorem consequence (e : Option Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 70).take 8 = ["מִשָּׁעָה", "רִאשׁוֹנָה", "הָיָה", "רוֹצֶה", "בָהֶן", "וְעַכְשָׁיו", "חָזַר", "בּוֹ."] ∧
     (words.drop 83).take 7 = ["מְכֵּיוָן", "שֶׁאָמַר.", "אֵי", "אֶיפְשִׁי.", "זָכוּ", "בָהֶן", "הַיּוֹרְשִׁין."]) ∧
    ((heirs e true && heirs e false) = true ↔ e = some false) := by
  refine ⟨by decide, ?_⟩
  cases e with
  | none => decide
  | some b => cases b <;> decide

end Talmud.ThePriestsRefusalAndTheHeirs
