import VerifiedTalmud.Catalog
/-! 78a:10. The preceding explanation locates a use for Rava’s rule under Rabbi Elazar. Rabbi Yehoshua’s separate reading already demands both named parental categories for the lamb case. Model only those textual qualifications. The answer invokes Rabbi Shimon’s classification of a non-cloven animal from a permitted line. The legal illustration requires that ancestry and the individual animal’s status can differ. -/
namespace Talmud.TheClassificationInTheLambQuestion
open Catalog

def words : List String := ["וטהורה", "מטמאה", "מי", "מיעברא", "אין", "דקיי\"ל"]
def context78ap9 : List String := ["אמר", "לך", "ר\"א", "כי", "איתמר", "דרבא", "לטמא", "שנולד", "מן", "הטהור", "ועיבורו", "מן", "הטמא", "ודלא", "כרבי", "יהושע", "דאי", "ר'", "יהושע", "משה", "כשבים", "ושה", "עזים", "נפקא", "ליה", "עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה"]
def context78ap8 : List String := ["ולרבי", "אלעזר", "דמתיר", "בכלאים", "דתנן", "ר\"א", "מתיר", "בכלאים", "מפני", "שהוא", "שה", "למאי", "הלכתא"]
def context78bp1 : List String := ["דאיעבר", "מקלוט", "כר'", "שמעון"]


def fromFlock (paternal maternal : Bool) := paternal && maternal
def exampleFits (disqualified permittedLine : Bool) := disqualified && permittedLine

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context78ap9.drop 5).take 1 = ["דרבא"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context78ap8.drop 0).take 2 = ["ולרבי", "אלעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context78ap9.drop 14).take 2 = ["כרבי", "יהושע"]) else
  if p = «shimon-bar-yochai» then decide ((context78bp1.drop 2).take 2 = ["כר'", "שמעון"]) else
  false

theorem parentage (father mother : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context78ap9.drop 25).take 6 = ["עד", "שיהא", "אביו", "כבש", "ואמו", "כבשה"] ∧
     (words.drop 0).take 4 = ["וטהורה", "מטמאה", "מי", "מיעברא"]) ∧
    (fromFlock father mother = false ↔ father = false ∨ mother = false) := by
  refine ⟨by decide, ?_⟩
  cases father <;> cases mother <;> decide

theorem distinction (barred line : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context78bp1.drop 0).take 2 = ["דאיעבר", "מקלוט"] ∧
     (words.drop 4).take 2 = ["אין", "דקיי\"ל"]) ∧
    ((exampleFits barred line = true ↔ barred = true ∧ line = true) ∧ exampleFits (!line) line = false) := by
  refine ⟨by decide, ?_⟩
  cases barred <;> cases line <;> decide

end Talmud.TheClassificationInTheLambQuestion
