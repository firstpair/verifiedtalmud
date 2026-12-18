import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:23. In the reply to the priest, the direction concerning danger precedes the expression of uncertainty about filial honor. Check the order of the conditional farewell and the interpretation as permission without converting the earlier uncertainty into a categorical answer. -/
namespace Talmud.YohananJourneyFarewell
open Catalog

def words : List String := ["מַהוּ", "שֶׁיִּטָּמֵא", "כֹהֵן", "לִכְבוֹד", "אָבִיו", "וְאִמּוֹ.", "רִבִּי", "יָסָא", "שָׁמַע", "דְּאָתַת", "אִימֵּיהּ", "לְבוֹצְרָה.", "אָתָא", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן", "מַהוּ", "לָצֵאת.", "אָמַר", "לֵיהּ", "אִי", "מִפְּנֵי", "סַכָּנַת", "דְּרָכִים", "צֵא.", "אִי", "מִשּׁוּם", "כְּבוֹד", "אָבִיו", "וְאִמּוֹ", "אֵינִי", "יוֹדֵעַ.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "עוֹד", "הִיא", "צְרִיכָה.", "אַטְרַח", "רִבִּי", "יוֹחָנָן", "עֲלוֹי", "וָמַר", "אִם", "גָּמַרְתָּ", "לָצֵאת", "תָּבֹא", "בְשָׁלוֹם.", "שָׁמַע", "רִבִּי", "אֶלְעָזָר", "וָמַר", "אֵין", "רְשׁוּת", "גְּדוֹלָה", "מִזּוֹ."]

def dangerAt : Nat := 20
def undecidedAt : Nat := 30
def farewellAt : Nat := 49
def inferenceAt : Nat := 55

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 53).take 1 = ["אֶלְעָזָר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 6).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 33).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem textualCase  :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 5 = ["שָׁאַל", "לְרִבִּי", "יוֹחָנָן", "מַהוּ", "לָצֵאת."] ∧
     (words.drop 20).take 5 = ["אִי", "מִפְּנֵי", "סַכָּנַת", "דְּרָכִים", "צֵא."] ∧
     (words.drop 25).take 7 = ["אִי", "מִשּׁוּם", "כְּבוֹד", "אָבִיו", "וְאִמּוֹ", "אֵינִי", "יוֹדֵעַ."]) ∧
    (dangerAt < undecidedAt ∧ undecidedAt < farewellAt)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold dangerAt undecidedAt farewellAt
  decide

theorem consequence  :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 5 = ["אִם", "גָּמַרְתָּ", "לָצֵאת", "תָּבֹא", "בְשָׁלוֹם."] ∧
     (words.drop 51).take 8 = ["שָׁמַע", "רִבִּי", "אֶלְעָזָר", "וָמַר", "אֵין", "רְשׁוּת", "גְּדוֹלָה", "מִזּוֹ."]) ∧
    (undecidedAt < farewellAt ∧ farewellAt < inferenceAt)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold undecidedAt farewellAt inferenceAt
  decide

end Talmud.YohananJourneyFarewell
