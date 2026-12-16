import VerifiedTalmud.Catalog
/-! 11a:1. The Hebrew for valley shares its first two root letters and final qof with the adjective deep, which inserts a vav. The location becomes a reference to deep counsel. The place name returns with a preposition in the description of Abraham’s burial. The ensuing citation describes the future of his descendants. The passage opens with a separate example from Samuel. -/
namespace Talmud.TheDepthOfTheValleyOfHebron
open Catalog

def words : List String := ["דכתיב", "(שמואל", "ב", "יב,", "יא)", "הנני", "מקים", "עליך", "רעה", "מביתך", "כיוצא", "בדבר", "אתה", "אומר", "(בראשית", "לז,", "יד)", "וישלחהו", "מעמק", "חברון", "א\"ר", "חנינא", "בר", "פפא", "בעצה", "עמוקה", "של", "אותו", "צדיק", "שקבור", "בחברון", "דכתיב", "(בראשית", "טו,", "יג)", "ידוע", "תדע", "כי", "גר", "יהיה", "זרעך"]

abbrev valley117 := words[18]!.toList.drop 1
abbrev deep117 := words[25]!.toList.take 3

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 1).take 1 = ["(שמואל"]) else
  if p = «joseph» then decide ((words.drop 17).take 1 = ["וישלחהו"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 21).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «abraham» then decide ((words.drop 27).take 2 = ["אותו", "צדיק"]) else
  false

theorem textualCase  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 17).take 3 = ["וישלחהו", "מעמק", "חברון"] ∧
     (words.drop 24).take 2 = ["בעצה", "עמוקה"]) ∧
    (valley117 = ['ע','מ','ק'] ∧ deep117 = ['ע','מ','ו'] ∧ words[25]!.toList[3]? = some 'ק') := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 27).take 4 = ["אותו", "צדיק", "שקבור", "בחברון"] ∧
     (words.drop 35).take 6 = ["ידוע", "תדע", "כי", "גר", "יהיה", "זרעך"]) ∧
    (words[19]!.toList = words[30]!.toList.drop 1 ∧ words.getLast? = some "זרעך") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDepthOfTheValleyOfHebron
