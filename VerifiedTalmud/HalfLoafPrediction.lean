import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HalfLoafPrediction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:13.
MODELING: The astrologer's initial prediction concerns the departure and return of two students. Compare the original conditional with a retrospective exception for the gift of half a loaf. The latter models a proposed explanation of the report without proving causation. -/

def forecast (depart : Prop) (returnBoth : Prop) := depart → ¬returnBoth

def qualified (depart : Prop) (returnBoth : Prop) (gaveHalf : Prop) := depart ∧ ¬gaveHalf → ¬returnBoth

def attribution13 : List String := ["תְּרֵין", "תַּלְמִידִין", "מִן", "דְּרִבִּי", "חֲנִינָה", "הֲווֹן", "נָפְקִין", "מִקְטוֹעַ", "כִּיסִּין.", "חַמְתּוֹן", "חָדָא", "אִיסְטְרוֹלוֹגוּס.", "אִילֵּין", "תְּרֵין", "מִי", "נָפְקִין", "וְלָא", "חָזְרִין.", "מִי", "נָפְקִין", "פְּגַע", "בָּהוֹן", "חַד", "סָב.", "אֲמַר", "לוֹן.", "זָכוּן", "עִמִּי.", "דְּאִית", "לִי", "תְלָתָא", "יוֹמִין", "דְּלָא", "טֲעַמִית", "כְּלוּם.", "וַהֲוָה", "עִמּוֹן", "חַד", "עִיגּוּל.", "קַצּוֹן", "פַּלְגָּא", "וִיהֲבִינֵיהּ", "לֵיהּ.", "אֲכַל", "וּצְלִִי", "עֲלֵיהוֹן.", "אָמַר", "לוֹן.", "תִּתְקַיֵים", "לְכוֹן", "נַפְשֵׁיכוֹן", "בְּהָדֵין", "יוֹמָא.", "הֵיךְ", "דְּקִיַימְתּוֹן", "לִי", "נַפְשִׁי", "בְּהָדֵין", "יוֹמָא.", "נַפְקוּן", "בְּשָׁלֹם", "וְחָזְרוּן", "בְּשָׁלֹם.", "וַהֲווּ", "תַמָּן", "בְּנֵי", "אִינַשׁ", "דְּשָׁמְעוּן", "קָלֵיהּ.", "אָמְרִין", "לֵיהּ.", "וְלֹא", "כֵן", "אָמַרְתָּ.", "אִילֵּין", "תְּרֵין", "מִי", "נָפְקִין", "וְלָא", "חָזְרִין.", "אֲמַר.", "אִי", "דְהָכָא", "גַבְרָא", "שֶׁקֶר", "דְּאִיסְתְרוֹלוֹגִיּיָא", "דִידֵיהּ", "שְׁקָרִין.", "אֲפִילוּ", "כֵן", "אָזְלוֹן", "וּפִשָׂפְּשׂוֹן", "וְאַשְׁכְּחוֹן", "חֲכִינָה", "פַּלְגָּא", "בְּהָדָא", "מוּבְלָא", "וּפַּלְגָּא", "בְּהָדָא", "מוּבְלָא.", "אָמְרוּ.", "מַה", "טִיבוּ", "עַבַדְתּוֹן", "יוֹמָא", "דֵין.", "וְתַנְיָין", "לֵיהּ", "עוּבְדָא.", "אֲמַר.", "וּמַה", "הַהוּא", "גַבְרָא", "יְכִיל", "עֲבִיד.", "דֶּאֱלֹהָהוֹן", "דִּי", "יְהוּדַאִי", "מִתְפַּיֵיס", "בְּפַלְגּוּת", "עִיגּוּל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution13.drop 3).take 2 = ["דְּרִבִּי", "חֲנִינָה"]) else
  false

theorem exactEffectOfTheException (depart : Prop) (returnBoth : Prop) (gaveHalf : Prop) : (participant «rabbi-chanina-b-chama» = true) ∧
    ((qualified depart returnBoth gaveHalf ∧ ¬forecast depart returnBoth) ↔ depart ∧ returnBoth ∧ gaveHalf) := by
  refine ⟨by decide, ?_⟩
  unfold forecast qualified at *
  grind

theorem whatTheWitnessesCannotSettle (depart : Prop) (gaveHalf : Prop) : (participant «rabbi-chanina-b-chama» = true) ∧
    (depart → gaveHalf → qualified depart True gaveHalf ∧ qualified depart False gaveHalf ∧ ¬forecast depart True ∧ forecast depart False) := by
  refine ⟨by decide, ?_⟩
  unfold forecast qualified at *
  grind

end Talmud.HalfLoafPrediction
