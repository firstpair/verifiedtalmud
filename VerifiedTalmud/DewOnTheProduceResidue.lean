import VerifiedTalmud.Catalog
/-! 87b:20, 87b:21. The discussion moves from drawing water to the second permission of Rabbi Ḥananya ben Akavya. With a known purpose, gathering specifically for dew controls the test regardless of the local presumption. Complete the qualification on the next page. With the Tiberias presumption fixed, an unreported reason receives the same treatment as saving working time. An express intention for dew overrides it. -/
namespace Talmud.DewOnTheProduceResidue
open Catalog

def paragraph20 : List String := ["ממלאין", "מים", "מגזוזטרא", "בשבת", "הא", "דאמרן", "וטומנין", "בעצה", "מאי", "היא", "דתניא", "השכים", "להביא", "פסולת", "אם", "בשביל", "שיש", "עליו", "טל", "הרי", "הוא", "בכי", "יותן"]
def paragraph21 : List String := ["ואם", "בשביל", "שלא", "יבטל", "ממלאכתו", "אינו", "בכי", "יותן", "וסתם"]
def context87bp19 : List String := ["ת\"ר", "ג'", "דברים", "התיר", "רבי", "חנניא", "בן", "עקביא", "לאנשי", "טבריא", "ממלאין", "מים", "מגזוזטרא", "בשבת", "וטומנין", "בעצה", "ומסתפגין", "באלונטית"]
def context88ap1 : List String := ["אנשי", "טבריא", "כמי", "שלא", "יבטל", "ממלאכתו", "דמי"]
def words : List String := paragraph20 ++ paragraph21

def willing (reported wantsDew workDefault : Bool) :=
  if reported then wantsDew else !workDefault

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((context87bp19.drop 4).take 4 = ["רבי", "חנניא", "בן", "עקביא"]) else
  false

theorem motive (dew usual : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 0).take 6 = ["ממלאין", "מים", "מגזוזטרא", "בשבת", "הא", "דאמרן"] ∧
     (words.drop 11).take 12 = ["השכים", "להביא", "פסולת", "אם", "בשביל", "שיש", "עליו", "טל", "הרי", "הוא", "בכי", "יותן"]) ∧
    (willing true dew usual = dew ∧ willing true true usual = true) := by
  refine ⟨by decide, ?_⟩
  cases dew <;> cases usual <;> decide

theorem presumption (r d : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     (context88ap1.drop 0).take 7 = ["אנשי", "טבריא", "כמי", "שלא", "יבטל", "ממלאכתו", "דמי"] ∧
     (words.drop 23).take 9 = ["ואם", "בשביל", "שלא", "יבטל", "ממלאכתו", "אינו", "בכי", "יותן", "וסתם"]) ∧
    (willing false d true = willing true false true ∧ (willing r d true = true ↔ r = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.DewOnTheProduceResidue
