import VerifiedTalmud.Catalog
/-! 122a:3–6. Model just the two drawings described before Elazar, Joshua and Israel. Among maps on those two tribes, the announced and drawn pairings identify a unique assignment. The draws for Zebulun and Naphtali give distinct districts. Under the stated assignments, equality of the districts forces equality of the corresponding tribes. -/
namespace Talmud.ElazarAndJoshuaAtTheTwoUrns
open Catalog

def paragraph3 : List String := ["ולא", "נתחלקה", "אלא", "בגורל", "שנאמר", "(במדבר", "כו,", "נה)", "אך", "בגורל", "ולא", "נתחלקה", "אלא", "באורים", "ותומים", "שנאמר", "על", "פי", "הגורל"]
def paragraph4 : List String := ["הא", "כיצד", "אלעזר", "מלובש", "אורים", "ותומים", "ויהושע", "וכל", "ישראל", "עומדים", "לפניו", "וקלפי", "של", "שבטים", "וקלפי", "של", "תחומין", "מונחין", "לפניו"]
def paragraph5 : List String := ["והיה", "מכוין", "ברוח", "הקדש", "ואומר", "זבולן", "עולה", "תחום", "עכו", "עולה", "עמו", "טרף", "בקלפי", "של", "שבטים", "ועלה", "בידו", "זבולן", "טרף", "בקלפי", "של", "תחומין", "ועלה", "בידו", "תחום", "עכו"]
def paragraph6 : List String := ["וחוזר", "ומכוין", "ברוח", "הקדש", "ואומר", "נפתלי", "עולה", "ותחום", "גינוסר", "עולה", "עמו", "טרף", "בקלפי", "של", "שבטים", "ועלה", "בידו", "נפתלי", "טרף", "בקלפי", "של", "תחומין", "ועלה", "בידו", "תחום", "גינוסר", "וכן", "כל", "שבט", "ושבט"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive Tribe where
  | zebulun | naphtali
  deriving DecidableEq
inductive District where
  | acre | ginosar
  deriving DecidableEq
def matchesDraws (f : Tribe → District) := f .zebulun = .acre ∧ f .naphtali = .ginosar

def inPassage (p : Person) : Bool :=
  if p = «elazar» then decide ((words.drop 21).take 1 = ["אלעזר"]) else
  if p = «joshua» then decide ((words.drop 25).take 1 = ["ויהושע"]) else
  false

theorem textualCase (f g : Tribe → District) :
    (inPassage «elazar» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 0).take 4 = ["ולא", "נתחלקה", "אלא", "בגורל"] ∧
     (words.drop 21).take 9 = ["אלעזר", "מלובש", "אורים", "ותומים", "ויהושע", "וכל", "ישראל", "עומדים", "לפניו"] ∧
     (words.drop 53).take 3 = ["ועלה", "בידו", "זבולן"] ∧
     (words.drop 60).take 4 = ["ועלה", "בידו", "תחום", "עכו"]) ∧
    (matchesDraws f → matchesDraws g → f = g) := by
  refine ⟨by decide, ?_⟩
  intro a b; funext t; cases t
  · exact a.1.trans b.1.symm
  · exact a.2.trans b.2.symm

theorem consequence (f : Tribe → District) (a b : Tribe) :
    (inPassage «elazar» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 43).take 6 = ["זבולן", "עולה", "תחום", "עכו", "עולה", "עמו"] ∧
     (words.drop 69).take 6 = ["נפתלי", "עולה", "ותחום", "גינוסר", "עולה", "עמו"] ∧
     (words.drop 86).take 4 = ["ועלה", "בידו", "תחום", "גינוסר"]) ∧
    (matchesDraws f → f a = f b → a = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u,v⟩; cases a <;> cases b <;> simp [u,v]

end Talmud.ElazarAndJoshuaAtTheTwoUrns
